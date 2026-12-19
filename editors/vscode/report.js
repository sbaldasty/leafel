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

// What has theorems of its own: the routines, and the records whose invariants call routines
// that have a `requires`.
const owners = file => [...file.routines, ...(file.records ?? [])]

// Which mark goes beside each line: the worst of what is there.
function marks(file) {
  const lines = new Map()
  const add = (line, mark) => {
    const old = lines.get(line) ?? 'proved'
    lines.set(line, worst.indexOf(mark) > worst.indexOf(old) ? mark : old)
  }
  for (const r of owners(file)) {
    const own = file.theorems.filter(t => t.owner === r.name).map(mark)
    add(r.line, r.verified ? 'proved' : own.includes('broken') ? 'broken' : 'unproved')
  }
  for (const t of file.theorems) for (const p of places(t)) add(p.line, mark(t))
  return lines
}

// The theorems behind the mark beside a line, worst first: those shown there, and
// a routine's or record's own theorems on the line where it begins.
function theoremsAt(file, line) {
  const starting = owners(file).filter(r => r.line === line).map(r => r.name)
  const here = file.theorems.filter(t => starting.includes(t.owner) || places(t).some(p => p.line === line))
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

// How far along a routine or record is.
function summary(file, routine) {
  const own = file.theorems.filter(t => t.owner === routine.name)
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

// The names that the start of a declaration binds: its parameters, and the
// variables of `let`, `∀`, `∃` and `match`. Comments are left out.
function bound(declaration) {
  const code = declaration.replace(/--.*$/gm, '')
  const names = new Set()
  for (const [, ps] of code.matchAll(/\(([\w\s]+):/g)) ps.split(/\s+/).forEach(x => names.add(x))
  for (const [, x] of code.matchAll(/(?:\blet|∀|∃|\bforall|\bexists)\s+(\w+)/g)) names.add(x)
  for (const [, x, xs] of code.matchAll(/\|\s*(\w+)\s*::\s*(\w+)/g)) names.add(x).add(xs)
  return names
}

// Where the routine, predicate, function, type, record or form of a type named at an offset of a source file is declared, as
// the offset of its name, or -1. A variable of the same name hides it, and a clause's
// name isn't a use of it.
function definitionAt(text, offset) {
  let start = offset
  while (start > 0 && /\w/.test(text[start - 1])) start--
  const name = /^[A-Za-z_]\w*/.exec(text.slice(start))?.[0]
  if (!name || start + name.length < offset) return -1
  if (/^\s*:(?![:=])/.test(text.slice(start + name.length))) return -1
  // A form is declared as in `| Circle (r : Int)` or `| Dot`, unlike a case of a `match`.
  const declarations = [...text.matchAll(/^[^\S\n]*(?:routine|predicate|function|type|record)\s+(\w+)/gm),
    ...text.matchAll(/^[^\S\n]*\|[^\S\n]*([A-Z]\w*)(?=[^\S\n]*(?:\(|$))/gm)].sort((a, b) => a.index - b.index)
  const declaration = declarations.find(d => d[1] === name)
  if (!declaration) return -1
  const at = declaration.index + declaration[0].length - name.length
  // As far as the end of the line, to see `count` bind `total` in `(total count : Int)`.
  const end = text.indexOf('\n', start)
  const around = declarations.filter(d => d.index <= start).pop()
  if (at !== start && around && bound(text.slice(around.index, end < 0 ? text.length : end)).has(name)) return -1
  return at
}

module.exports = {
  character, definitionAt, findProof, mark, marks, owners, places, problem, proofStub, restOfLine, summary, theoremsAt, wordAt
}
