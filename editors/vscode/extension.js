const { execFile } = require('child_process')
const fs = require('fs')
const os = require('os')
const path = require('path')
const vscode = require('vscode')
const report = require('./report')

/** Projects by root directory. */
const projects = new Map()

let output, diagnostics, statusBar, icons
const lensesChanged = new vscode.EventEmitter()

/** The root of the project that a source or proofs file belongs to, if any. */
function rootOf(file) {
  const dir = path.dirname(file)
  const root = path.dirname(dir)
  const name = path.parse(file).name
  const isSource = path.basename(dir) === 'src' && file.endsWith('.leafel')
  const isProofs = path.basename(dir) === 'Proofs' && file.endsWith('.lean') &&
    fs.existsSync(path.join(root, 'src', `${name}.leafel`))
  const isProject = ['lakefile.toml', 'lakefile.lean'].some(f => fs.existsSync(path.join(root, f)))
  return (isSource || isProofs) && isProject ? root : undefined
}

function projectOf(document) {
  const root = document && document.uri.scheme === 'file' ? rootOf(document.uri.fsPath) : undefined
  if (!root) return undefined
  if (!projects.has(root)) projects.set(root, new Project(root))
  return projects.get(root)
}

class Project {
  constructor(root) {
    this.root = root
    /** What `leafel status --json` said last. */
    this.files = []
    this.failure = undefined
    this.running = 0
    this.queue = Promise.resolve()
  }

  /** The report on a source file, if it was checked. */
  fileFor(document) {
    return this.files.find(f => path.join(this.root, f.file) === document.uri.fsPath)
  }

  leafel(...args) {
    const [command, ...first] = vscode.workspace.getConfiguration('leafel', vscode.Uri.file(this.root)).get('command')
    // VSCode doesn't always inherit the PATH that a terminal has.
    const PATH = [process.env.PATH, path.join(os.homedir(), '.elan', 'bin')].join(path.delimiter)
    const options = { cwd: this.root, env: { ...process.env, PATH }, maxBuffer: 1 << 28 }
    return new Promise((resolve, reject) => {
      execFile(command, [...first, ...args], options, (error, stdout, stderr) => {
        if (!error) return resolve(stdout)
        reject(new Error((stdout + stderr).trim() || error.message))
      })
    })
  }

  /** Run `leafel` commands and then refresh. One thing runs at a time. */
  refresh(...commands) {
    if (!vscode.workspace.isTrusted) return Promise.resolve()
    this.running++
    showStatusBar()
    this.queue = this.queue.then(async () => {
      let said = ''
      try {
        for (const c of commands) said += await this.leafel(c)
      } catch (e) {
        // The status explains mistakes in the source, so it's worth asking even now.
        said = e.message
      }
      try {
        // A newer request will ask again.
        if (this.running === 1) this.files = JSON.parse(await this.leafel('status', '--json'))
        this.failure = undefined
      } catch (e) {
        this.files = []
        this.failure = e.message
        output.appendLine(e.message)
      }
      this.running--
      try {
        this.show()
      } catch (e) {
        output.appendLine(e.stack)
      }
      return said
    })
    return this.queue
  }

  show() {
    this.showProblems()
    vscode.window.visibleTextEditors.forEach(showMarks)
    showMarkedLines()
    lensesChanged.fire()
    showStatusBar()
  }

  showProblems() {
    const found = []
    const hasLean = vscode.extensions.getExtension('leanprover.lean4')
    for (const f of this.files) {
      const uri = vscode.Uri.file(path.join(this.root, f.file))
      const lines = fs.readFileSync(uri.fsPath, 'utf8').split(/\r?\n/)
      const range = (p, extent) => {
        const [start, end] = extent(lines[p.line - 1] ?? '', p.column)
        return new vscode.Range(p.line - 1, start, p.line - 1, end)
      }
      const problems = []
      const add = (range, message, severity) => {
        const d = new vscode.Diagnostic(range, message, severity)
        d.source = 'leafel'
        problems.push(d)
        return d
      }
      if (f.state === 'invalid') add(range(f, report.wordAt), f.message, vscode.DiagnosticSeverity.Error)
      for (const d of f.leanSorry ?? []) add(range(d, report.restOfLine), d.message, vscode.DiagnosticSeverity.Warning)
      for (const t of f.theorems ?? []) {
        if (t.status === 'proved') continue
        const severity = t.status === 'broken' ? vscode.DiagnosticSeverity.Error : vscode.DiagnosticSeverity.Warning
        for (const p of report.places(t)) {
          const atCall = t.kind === 'requires'
          const d = add(range(p, atCall ? report.wordAt : report.restOfLine), report.problem(t), severity)
          d.code = t.name
          if (!atCall) d.relatedInformation = t.suspects.map(s => new vscode.DiagnosticRelatedInformation(
            new vscode.Location(uri, range(s, report.wordAt)), `${s.note} isn't proved automatically`))
        }
      }
      found.push([uri, problems])
      // The Lean extension reports these itself.
      const proofs = vscode.Uri.file(path.join(this.root, 'Proofs', `${f.module}.lean`))
      found.push([proofs, hasLean ? [] : (f.proofErrors ?? []).map(e => {
        const at = new vscode.Position(e.line - 1, e.column - 1)
        return new vscode.Diagnostic(new vscode.Range(at, at), e.message)
      })])
    }
    diagnostics.forEach(uri => { if (rootOf(uri.fsPath) === this.root) diagnostics.delete(uri) })
    diagnostics.set(found)
  }
}

/** Marks in the margin: proved, unproved or broken. */
function showMarks(editor) {
  if (editor.document.languageId !== 'leafel') return
  const file = projectOf(editor.document)?.fileFor(editor.document)
  const marks = file?.state === 'checked' ? [...report.marks(file)] : []
  for (const [name, icon] of Object.entries(icons)) {
    const lines = marks.filter(([, mark]) => mark === name)
    editor.setDecorations(icon, lines.map(([line]) => new vscode.Range(line - 1, 0, line - 1, 0)))
  }
}

/** Which lines of the active editor have a mark, so that only they offer to go to a proof. */
function showMarkedLines() {
  const document = vscode.window.activeTextEditor?.document
  const file = projectOf(document)?.fileFor(document)
  const lines = file?.state === 'checked' ? [...report.marks(file).keys()] : []
  vscode.commands.executeCommand('setContext', 'leafel.markedLines', lines)
}

function showStatusBar() {
  const document = vscode.window.activeTextEditor?.document
  const project = projectOf(document)
  if (!project) return statusBar.hide()
  const checked = project.files.filter(f => f.state === 'checked')
  const routines = checked.flatMap(f => f.routines)
  const records = checked.flatMap(f => f.records ?? [])
  const all = [...routines, ...records]
  const verified = all.filter(r => r.verified).length
  const leftovers = checked.flatMap(f => f.proofErrors).length
  const count = things => `${things.filter(r => r.verified).length} of ${things.length}`
  statusBar.command = 'leafel.check'
  statusBar.tooltip = `${count(routines)} routines ${records.length ? `and ${count(records)} records ` : ''}verified. ` +
    'Click to regenerate and check.'
  if (!vscode.workspace.isTrusted) {
    statusBar.text = '$(shield) Leafel'
    statusBar.tooltip = 'Checking a project builds its Lean files, so it needs a trusted workspace.'
    statusBar.command = 'workbench.trust.manage'
  } else if (project.running > 0) {
    statusBar.text = '$(loading~spin) Leafel'
  } else if (project.failure) {
    statusBar.text = '$(error) Leafel'
    statusBar.tooltip = project.failure.slice(0, 1000)
  } else if (project.files.some(f => f.state === 'invalid')) {
    statusBar.text = '$(error) Leafel'
    statusBar.tooltip = 'There is a mistake in the source: see the Problems panel.'
  } else if (project.files.some(f => f.state === 'stale')) {
    statusBar.text = '$(warning) Leafel: out of date'
    statusBar.tooltip = "The generated files aren't what the source generates. Click to regenerate them."
  } else {
    const done = verified === all.length && leftovers === 0
    statusBar.text = `${done ? '$(check)' : '$(circle-large-outline)'} Leafel ${verified}/${all.length}`
    if (leftovers > 0) statusBar.tooltip += ` The proofs have ${leftovers} error(s).`
  }
  statusBar.show()
}

/** A line above each routine, and each record and type that has theorems, that says how far along it is. */
const lenses = {
  onDidChangeCodeLenses: lensesChanged.event,
  provideCodeLenses(document) {
    const file = projectOf(document)?.fileFor(document)
    if (file?.state !== 'checked') return []
    const text = document.getText()
    return report.owners(file).flatMap(r => {
      // Look for it, since it may have moved since the last check.
      const at = text.search(new RegExp(`^[^\\S\\n]*(?:routine|record|type)\\s+${r.name}\\b`, 'm'))
      if (at < 0) return []
      const range = new vscode.Range(document.positionAt(at), document.positionAt(at))
      const title = report.summary(file, r)
      return [new vscode.CodeLens(range, { title, command: 'leafel.theorems', arguments: [r.name] })]
    })
  }
}

const statusWords = { proved: 'Proved', unproved: 'Not proved', broken: 'Broken proof', axiom: 'Uses an extra axiom' }

/** Hovering over a clause shows its theorem. */
const hovers = {
  provideHover(document, position) {
    const file = projectOf(document)?.fileFor(document)
    if (file?.state !== 'checked' || document.isDirty) return undefined
    const line = document.lineAt(position.line).text
    const here = file.theorems.filter(t => [t, ...report.places(t)].some(p => {
      if (p.line !== position.line + 1) return false
      const [start, end] = (t.kind === 'requires' ? report.wordAt : report.restOfLine)(line, p.column)
      return start <= position.character && position.character <= end
    }))
    if (here.length === 0) return undefined
    return new vscode.Hover(here.map(t => {
      const link = `command:leafel.openProof?${encodeURIComponent(JSON.stringify([document.uri.fsPath, t.name]))}`
      const text = new vscode.MarkdownString()
      text.isTrusted = { enabledCommands: ['leafel.openProof'] }
      text.appendMarkdown(`**${statusWords[t.status]}** · [${t.name}](${link})`)
      text.appendCodeblock(t.statement, 'lean4')
      return text
    }))
  }
}

/** Going to where a routine, predicate or record is declared. Source files don't import each other. */
const definitions = {
  provideDefinition(document, position) {
    const at = report.definitionAt(document.getText(), document.offsetAt(position))
    if (at < 0) return undefined
    const start = document.positionAt(at)
    return new vscode.Location(document.uri, document.getWordRangeAtPosition(start) ?? start)
  }
}

const fixes = {
  provideCodeActions(document, range, context) {
    return context.diagnostics.filter(d => d.source === 'leafel' && d.code).flatMap(d => {
      const action = (title, command, ...args) => {
        const a = new vscode.CodeAction(title, vscode.CodeActionKind.QuickFix)
        a.command = { title, command, arguments: args }
        a.diagnostics = [d]
        return a
      }
      return [action('Prove what can be proved automatically', 'leafel.prove'),
        action(`Go to the proof of ${d.code}`, 'leafel.openProof', document.uri.fsPath, d.code)]
    })
  }
}

/** Open a theorem's proof. If there isn't one, begin it, but leave saving to the user. */
async function openProof(source, theorem) {
  const file = path.join(rootOf(source), 'Proofs', `${path.parse(source).name}.lean`)
  const document = await vscode.workspace.openTextDocument(file)
  if (report.findProof(document.getText(), theorem) < 0) {
    const edit = new vscode.WorkspaceEdit()
    edit.insert(document.uri, document.positionAt(document.getText().length), report.proofStub(theorem))
    await vscode.workspace.applyEdit(edit)
  }
  const at = document.positionAt(report.findProof(document.getText(), theorem))
  await vscode.window.showTextDocument(document, { selection: new vscode.Range(at, at) })
}

/** Open the proof of a theorem about a source file, after asking which if there are several. */
async function pickProof(document, theorems) {
  if (theorems.length === 0) return vscode.window.setStatusBarMessage('There are no theorems here', 5000)
  if (theorems.length === 1) return openProof(document.uri.fsPath, theorems[0].name)
  const icon = { proved: '$(check)', unproved: '$(circle-large-outline)', broken: '$(close)' }
  const picked = await vscode.window.showQuickPick(theorems.map(t => ({
    label: `${icon[report.mark(t)]} ${t.name}`, detail: t.description, theorem: t.name
  })), { placeHolder: 'Choose a theorem to open its proof' })
  if (picked) await openProof(document.uri.fsPath, picked.theorem)
}

/** The theorems about a routine or record, or about the whole file. */
async function showTheorems(owner) {
  const document = vscode.window.activeTextEditor?.document
  const file = projectOf(document)?.fileFor(document)
  if (file?.state !== 'checked') return
  await pickProof(document, file.theorems.filter(t => !owner || t.owner === owner))
}

/** The theorems behind the mark beside a line. The menu on the margin passes `{ lineNumber, uri }`. */
async function showTheoremsAt({ lineNumber, uri }) {
  const document = await vscode.workspace.openTextDocument(vscode.Uri.from(uri))
  const file = projectOf(document)?.fileFor(document)
  if (file?.state === 'checked') await pickProof(document, report.theoremsAt(file, lineNumber))
}

/** Run a command on the active project, after saving its files. */
async function onProject(run) {
  const project = projectOf(vscode.window.activeTextEditor?.document)
  if (!project || !vscode.workspace.isTrusted) return
  for (const d of vscode.workspace.textDocuments) if (d.isDirty && projectOf(d) === project) await d.save()
  return run(project)
}

async function prove(project) {
  const said = await project.refresh('prove')
  vscode.window.setStatusBarMessage(said.trim().split('\n').pop() || 'Nothing left to prove automatically', 8000)
}

async function verify(project) {
  output.show(true)
  output.appendLine(`Verifying ${project.root}`)
  // Wait for anything that is still running.
  await project.queue
  project.queue = project.leafel('verify').catch(e => e.message)
  output.appendLine(await project.queue)
}

exports.activate = context => {
  output = vscode.window.createOutputChannel('Leafel')
  diagnostics = vscode.languages.createDiagnosticCollection('leafel')
  statusBar = vscode.window.createStatusBarItem(vscode.StatusBarAlignment.Left)
  icons = Object.fromEntries(['proved', 'unproved', 'broken'].map(name => [name,
    vscode.window.createTextEditorDecorationType({
      gutterIconPath: context.asAbsolutePath(`icons/${name}.svg`), gutterIconSize: 'contain'
    })]))
  const opened = document => {
    // Opening a file checks it but writes nothing.
    if (document.languageId === 'leafel' && !projectOf(document)?.files.length) projectOf(document)?.refresh()
  }
  context.subscriptions.push(
    output, diagnostics, statusBar, lensesChanged, ...Object.values(icons),
    vscode.workspace.onDidOpenTextDocument(opened),
    vscode.workspace.onDidSaveTextDocument(document => {
      const project = projectOf(document)
      if (project) document.languageId === 'leafel' ? project.refresh('gen') : project.refresh()
    }),
    vscode.workspace.onDidGrantWorkspaceTrust(() => vscode.workspace.textDocuments.forEach(opened)),
    vscode.window.onDidChangeVisibleTextEditors(editors => editors.forEach(showMarks)),
    vscode.window.onDidChangeActiveTextEditor(() => { showStatusBar(); showMarkedLines() }),
    vscode.languages.registerCodeLensProvider('leafel', lenses),
    vscode.languages.registerHoverProvider('leafel', hovers),
    vscode.languages.registerDefinitionProvider('leafel', definitions),
    vscode.languages.registerCodeActionsProvider('leafel', fixes),
    vscode.commands.registerCommand('leafel.check', () => onProject(p => p.refresh('gen'))),
    vscode.commands.registerCommand('leafel.prove', () => onProject(prove)),
    vscode.commands.registerCommand('leafel.verify', () => onProject(verify)),
    vscode.commands.registerCommand('leafel.theorems', showTheorems),
    vscode.commands.registerCommand('leafel.theoremsAt', showTheoremsAt),
    vscode.commands.registerCommand('leafel.openProof', openProof))
  vscode.workspace.textDocuments.forEach(opened)
  showStatusBar()
  return { projectOf }
}
