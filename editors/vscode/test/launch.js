// Runs suite.js inside a VSCode with no window and a profile of its own.
// Build `leafel` first (`lake build` at the root of the repository).

const { spawnSync } = require('child_process')
const fs = require('fs')
const os = require('os')
const path = require('path')

const extension = path.dirname(__dirname)
const repository = path.join(extension, '..', '..')
// Next to the original, so that its relative paths still work.
const project = path.join(repository, 'examples', 'demo-vscode-copy')
const profile = fs.mkdtempSync(path.join(os.tmpdir(), 'leafel-vscode-'))
const result = path.join(profile, 'result.txt')

fs.rmSync(project, { recursive: true, force: true })
fs.cpSync(path.join(repository, 'examples', 'demo'), project, { recursive: true })
try {
  spawnSync(process.env.VSCODE || '/usr/share/code/code', [
    '--ozone-platform=headless', '--disable-gpu', '--disable-workspace-trust',
    '--user-data-dir', path.join(profile, 'data'), '--extensions-dir', path.join(profile, 'extensions'),
    `--extensionDevelopmentPath=${extension}`, `--extensionTestsPath=${path.join(__dirname, 'suite.js')}`, project
  ], { env: { ...process.env, LEAFEL_TEST_RESULT: result }, timeout: 180000, stdio: 'ignore' })
  const said = fs.existsSync(result) ? fs.readFileSync(result, 'utf8') : 'VSCode never ran the tests'
  console.log(said)
  process.exitCode = said === 'all tests passed' ? 0 : 1
} finally {
  fs.rmSync(project, { recursive: true, force: true })
  fs.rmSync(profile, { recursive: true, force: true })
}
