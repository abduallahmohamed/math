"""Validate the public research trees in a full clone, optionally with local sources."""
import csv
from pathlib import Path
from subprocess import check_output, run, DEVNULL

folder = Path(__file__).resolve().parent
root = folder.parents[1]
archive = 'erdos-straus/history/claude/erdos-straus'

def git(*args):
    return check_output(['git', *args], cwd=root, text=True).strip()

def require(condition, message):
    if not condition:
        raise ValueError(message)

previous = '3db00bf9dd0554656fc3943e15e735be8a3aad19'
sources = 0
with (folder / 'commits.tsv').open(encoding='utf-8') as stream:
    stages = list(csv.DictReader(stream, delimiter='\t'))
require(len(stages) == 7, 'Expected seven import stages')
for row in stages:
    source, commit, tree = (row[k] for k in ('source', 'import', 'project_tree'))
    require(git('rev-parse', commit + '^') == previous, 'Parent mismatch')
    require(git('rev-parse', f'{commit}:{archive}') == tree, 'Tree mismatch')
    require(git('show', '-s', '--format=%aI', commit) == row['author_date'], 'Date mismatch')
    require('Source-commit: ' + source in git('show', '-s', '--format=%B', commit), 'Source mismatch')
    if run(['git', 'cat-file', '-e', source], cwd=root, stderr=DEVNULL).returncode == 0:
        require(git('rev-parse', source + ':erdos-straus') == tree, 'Original differs')
        require(git('show', '-s', '--format=%an %ae %aI', source) ==
                git('show', '-s', '--format=%an %ae %aI', commit), 'Authorship mismatch')
        sources += 1
    previous = commit
require(git('rev-parse', 'HEAD:' + archive) == stages[-1]['project_tree'], 'Archive changed')
print(f'{len(stages)} published trees match the manifest. {sources} original trees compared locally.')
