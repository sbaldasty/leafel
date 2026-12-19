const assert = require('assert')
const fs = require('fs')
const path = require('path')
const vscode = require('vscode')
const report = require('../report')

async function tests() {
  assert.deepStrictEqual(report.restOfLine('  a: s = "😀 -- x" ∧ y  -- why', 3), [2, 22])
  assert.strictEqual(report.character('"😀" x', 5), 5)
  assert.strictEqual(report.findProof('theorem A.b.c.proof : x\ntheorem A.b.proof : y', 'A.b'), 24)
  const declared = 'predicate total {T} (f : T → T → Bool) := ∀ x : T, f x x\n' +
    'routine g (x : Int) : Bool\n  satisfies\n    total: total g\n  := x > 0\n' +
    'routine h (total count : Int) : Int := let n := total; n\n'
  const definitionOf = (needle, k = 1) => report.definitionAt(declared, declared.indexOf(needle) + k)
  assert.strictEqual(definitionOf('total g'), 10)
  assert.strictEqual(definitionOf('total g', 5), 10)
  assert.strictEqual(definitionOf('total:'), -1)
  assert.strictEqual(definitionOf('total count'), -1)
  assert.strictEqual(definitionOf('total; n'), -1)
  assert.strictEqual(definitionOf('f x x'), -1)
  const record = 'record Range\n  low high : Int\nroutine w (r : Range) : Int := r.high - r.low\n'
  assert.strictEqual(report.definitionAt(record, record.indexOf(': Range') + 3), 7)
  assert.strictEqual(report.definitionAt(record, record.indexOf('low')), -1)
  const bridged = 'function twice (x : Int) : Int from Lean\nroutine d (x : Int) : Int ensures a: result = twice x := x + x\n'
  assert.strictEqual(report.definitionAt(bridged, bridged.indexOf('twice x')), 9)
  const leanType = 'type Nat from Lean\nfunction f (n : Nat) : Int from Lean\n'
  assert.strictEqual(report.definitionAt(leanType, leanType.indexOf(': Nat') + 2), 5)
  const variant = 'type Shape\n  | Circle (r : Int)\n  | Dot\nroutine f (s : Shape) : Int := match s with\n  | Dot => 0\n  | Circle r => r\n'
  assert.strictEqual(report.definitionAt(variant, variant.indexOf('Dot =>')), variant.indexOf('Dot'))
  assert.strictEqual(report.definitionAt(variant, variant.indexOf('Circle r')), variant.indexOf('Circle'))

  const root = vscode.workspace.workspaceFolders[0].uri.fsPath
  const source = path.join(root, 'src', 'Demo.leafel')
  const proofs = path.join(root, 'Proofs', 'Demo.lean')
  const document = await vscode.workspace.openTextDocument(source)
  const editor = await vscode.window.showTextDocument(document)
  const { projectOf } = await vscode.extensions.getExtension('sbaldasty.leafel').activate()
  const project = projectOf(document)
  const lenses = async () => {
    const all = await vscode.commands.executeCommand('vscode.executeCodeLensProvider', document.uri, 100)
    return all.filter(l => l.command?.command === 'leafel.theorems').map(l => l.command.title)
  }
  const problems = () => vscode.languages.getDiagnostics(document.uri).map(d =>
    `${d.range.start.line + 1}: ${document.getText(d.range)}: ${d.message}`)
  const change = async (from, to) => {
    const at = document.getText().indexOf(from)
    assert(at >= 0, `the source doesn't contain ${from}`)
    const range = new vscode.Range(document.positionAt(at), document.positionAt(at + from.length))
    await editor.edit(e => e.replace(range, to))
    await document.save()
    await project.queue
  }

  // Opening the file checks it.
  await project.queue
  assert.strictEqual(project.failure, undefined)
  assert.deepStrictEqual(await lenses(), Array(26).fill('✓ verified'))
  assert.deepStrictEqual(problems(), [])

  // A record whose invariant calls a routine that has a `requires` has a theorem of its own.
  const scores = document.getText().split('\n').indexOf('record Scores') + 1
  assert.deepStrictEqual(report.theoremsAt(project.fileFor(document), scores).map(t => t.name),
    ['Demo.Scores.calls_largest.nonempty'])
  assert.strictEqual(report.marks(project.fileFor(document)).get(scores), 'proved')

  // Hovering over a clause shows its theorem.
  const clause = document.positionAt(document.getText().indexOf('divides_a') + 2)
  const hovers = await vscode.commands.executeCommand('vscode.executeHoverProvider', document.uri, clause)
  const hover = hovers.flatMap(h => h.contents.map(c => c.value)).join('\n')
  assert(hover.includes('**Proved**') && hover.includes('a % r_2 = 0'), hover)

  // A routine or predicate that is used leads to where it is declared.
  const definitions = async needle => {
    const at = document.positionAt(document.getText().indexOf(needle) + 1)
    const found = await vscode.commands.executeCommand('vscode.executeDefinitionProvider', document.uri, at)
    return found.map(d => document.lineAt((d.targetRange ?? d.range).start).text.trim().split(' (')[0])
  }
  assert.deepStrictEqual(await definitions('abs (x - y)'), ['routine abs'])
  assert.deepStrictEqual(await definitions('transitive f ∧'), ['predicate transitive {T}'])
  assert.deepStrictEqual(await definitions('transitive: transitive ge'), [])

  // Breaking the code breaks the proof, and what relies on it.
  await change('if x < 0 then -x', 'if x < 5 then -x')
  assert.deepStrictEqual((await lenses()).slice(0, 3),
    ['✗ 1 of 2 theorems proved', '✗ relies on `abs`, not verified yet', '✓ verified'])
  assert.deepStrictEqual(problems(), [
    '4: nonnegative: result ≥ 0: The proof no longer works: `abs` ensures `nonnegative: result ≥ 0`'])
  const [related] = vscode.languages.getDiagnostics(document.uri)[0].relatedInformation
  assert.strictEqual(document.getText(related.location.range), '-')
  assert.deepStrictEqual([...report.marks(project.fileFor(document))].slice(0, 3),
    [[2, 'broken'], [9, 'unproved'], [16, 'proved']])

  // A type error is shown where it is, and goes away once it is fixed.
  await change('if x < 5 then -x', 'if x then -x')
  assert.deepStrictEqual(problems(), ['6: x: expected type Bool, but this has type Int'])
  await change('if x then -x', 'if x < 0 then -x')
  assert.deepStrictEqual(problems(), [])

  // A definition from Lean that uses `sorry` is shown where the source declares it.
  const bridge = path.join(root, 'Bridge', 'Demo.lean')
  const lean = fs.readFileSync(bridge, 'utf8')
  fs.writeFileSync(bridge, lean.replace(':= Int.gcd a b', ':= sorry'))
  await project.refresh()
  const sorried = '212: function gcdOf (a b : Int) : Int from Lean: ' +
    '`gcdOf` uses `sorry` in Bridge/Demo.lean, so nothing that mentions it is proved'
  assert(problems().includes(sorried), problems().join('\n'))
  fs.writeFileSync(bridge, lean)
  await project.refresh()
  assert.deepStrictEqual(problems(), [])

  // A new clause has no proof until someone asks for one.
  await change('    same_size:', '    bounded: result ≥ x\n    same_size:')
  assert.deepStrictEqual(problems(), [
    '5: bounded: result ≥ x: Not proved: `abs` ensures `bounded: result ≥ x` (it can be proved automatically)'])
  await vscode.commands.executeCommand('leafel.prove')
  assert.deepStrictEqual(problems(), [])
  assert(fs.readFileSync(proofs, 'utf8').includes('theorem Demo.abs.bounded.proof'))

  // Going to a proof that doesn't exist begins one.
  await change('    same_size:', '    wrong: result > x\n    same_size:')
  await vscode.commands.executeCommand('leafel.openProof', source, 'Demo.abs.wrong')
  const opened = vscode.window.activeTextEditor.document
  assert.strictEqual(opened.uri.fsPath, proofs)
  assert(opened.getText().endsWith(report.proofStub('Demo.abs.wrong')))
  await opened.save()
  await project.queue
  assert.deepStrictEqual(problems(), ['6: wrong: result > x: Not proved: `abs` ensures `wrong: result > x`'])

  // The menu on a mark in the margin goes to the proof behind it, asking which if there are several.
  const proofAt = () => {
    const e = vscode.window.activeTextEditor
    return [e.document.uri.fsPath, e.document.lineAt(e.selection.active).text.split(' :')[0]]
  }
  const theoremsAt = line => vscode.commands.executeCommand('leafel.theoremsAt', { lineNumber: line, uri: document.uri })
  const routine = report.theoremsAt(project.fileFor(document), 2).map(t => t.name)
  assert.deepStrictEqual(routine.slice(0, 1), ['Demo.abs.wrong'])
  assert.deepStrictEqual(routine.slice(1).sort(), ['Demo.abs.bounded', 'Demo.abs.nonnegative', 'Demo.abs.same_size'])
  await theoremsAt(4)
  assert.deepStrictEqual(proofAt(), [proofs, 'theorem Demo.abs.nonnegative.proof'])
  await vscode.window.showTextDocument(document)
  const choosing = theoremsAt(2)
  await new Promise(resolve => setTimeout(resolve, 1000))
  await vscode.commands.executeCommand('workbench.action.acceptSelectedQuickOpenItem')
  await choosing
  assert.deepStrictEqual(proofAt(), [proofs, 'theorem Demo.abs.wrong.proof'])
}

exports.run = async () => {
  let said = 'all tests passed'
  try {
    await tests()
  } catch (e) {
    said = e.stack
  }
  fs.writeFileSync(process.env.LEAFEL_TEST_RESULT, said)
}
