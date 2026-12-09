// Making sense of what `leafel status --json` prints. Nothing here needs VSCode.

const worst = ['proved', 'unproved', 'broken']

// A theorem proved with the help of an extra axiom isn't proved.
const mark = theorem => (theorem.status === 'axiom' ? 'unproved' : theorem.status)

// `leafel` counts columns in code points and from 1, VSCode in UTF-16 units and from 0.
function character(lineText, column) {
  return [...lineText].slice(0, column - 1).join('').length
}

// From a position to the end of the code on its line, as [start, end].
function restOfLine(lineText, column) {
  const start = character(lineText, column)
  // Skip over strings, so that a `--` inside one isn't taken for a comment.
  const code = /^(?:"(?:\\.|[^"\\])*"|(?!--).)*/.exec(lineText.slice(start))[0]
  return [start, start + Math.max(code.trimEnd().length, 1)]
}

// The word or symbol at a position, as [start, end].
function wordAt(lineText, column) {
  const start = character(lineText, column)
  const word = /^\w+/.exec(lineText.slice(start))
  return [start, start + (word ? word[0].length : 1)]
}

// Where to show that a theorem isn't proved. A contract clause is shown where it is
// written, but a callee's `requires` where the call is.
function places(theorem) {
  const atCall = theorem.kind === 'requires'
  return atCall && theorem.suspects.length > 0 ? theorem.suspects : [theorem]
}

// Which mark goes beside each line: the worst of what is there.
function marks(file) {
  const lines = new Map()
  const add = (line, mark) => {
    const old = lines.get(line) ?? 'proved'
    lines.set(line, worst.indexOf(mark) > worst.indexOf(old) ? mark : old)
  }
  for (const r of file.routines) {
    const own = file.theorems.filter(t => t.routine === r.name).map(mark)
    add(r.line, r.verified ? 'proved' : own.includes('broken') ? 'broken' : 'unproved')
  }
  for (const t of file.theorems) for (const p of places(t)) add(p.line, mark(t))
  return lines
}

// The theorems behind the mark beside a line, worst first: those shown there, and
// a routine's own theorems on the line where it begins.
function theoremsAt(file, line) {
  const routines = file.routines.filter(r => r.line === line).map(r => r.name)
  const here = file.theorems.filter(t => routines.includes(t.routine) || places(t).some(p => p.line === line))
  return here.sort((a, b) => worst.indexOf(mark(b)) - worst.indexOf(mark(a)))
}

function problem(theorem) {
  const what = {
    unproved: 'Not proved',
    broken: 'The proof no longer works',
    axiom: 'Proved only by assuming an extra axiom'
  }[theorem.status]
  const hint = theorem.status === 'unproved' && theorem.suspects.length === 0
    ? ' (it can be proved automatically)' : ''
  return `${what}: ${theorem.description}${hint}`
}

function summary(file, routine) {
  const own = file.theorems.filter(t => t.routine === routine.name)
  const proved = own.filter(t => t.status === 'proved').length
  if (routine.verified) return '✓ verified'
  if (proved < own.length) return `✗ ${proved} of ${own.length} theorems proved`
  return `✗ relies on ${routine.unverifiedCallees.map(f => `\`${f}\``).join(', ')}, not verified yet`
}

// The offset of a theorem's proof in a proofs file, or -1.
function findProof(text, theorem) {
  const name = theorem.replace(/\./g, '\\.')
  return text.search(new RegExp(`^[^\\S\\n]*(?:theorem|lemma)\\s+${name}\\.proof(?![\\w.'])`, 'm'))
}

const proofStub = theorem =>
  `\ntheorem ${theorem}.proof : ${theorem} := by\n  leafel_paths\n  all_goals sorry\n`

module.exports = { character, findProof, mark, marks, places, problem, proofStub, restOfLine, summary, theoremsAt, wordAt }
