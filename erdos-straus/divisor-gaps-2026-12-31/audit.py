"""Check the declared module list, printed dependencies and numerical fixtures."""
from pathlib import Path
import re, sys, subprocess
if not __debug__:
    raise RuntimeError('Assertions must be enabled')
root=Path(__file__).resolve().parent
lean=root/'lean'
modules=(lean/'replay.sh').read_text().split('for x in ')[1].split('; do')[0].split()
assert len(set(modules))==len(modules)==82
reported=set()
for m in modules:
    src=(lean/(m+'.lean')).read_text()
    assert not re.search(r'\b(sorry|admit|native_decide|axiom)\b',src),m
    log=(lean/'build'/(m+'.log')).read_text()
    assert not re.search('sorry|error:|warning:',log),m
    for name,ax in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",log):
        assert set(ax.split(', ')) <= {'propext','Quot.sound','Classical.choice'},(m,name,ax)
        reported.add(name)
    reported.update(re.findall(r"'([^']+)' does not depend on any axioms",log))
for name in ['IntegralGap.bounds','IntegralGap.unbounded','UpperFamily.unbounded',
             'Multiple.Valley.equality_necessary','Multiple.Valley.equality_family',
             'Multiple.Valley.sharp','LargerSieve.gallagher','LargerSieve.siftedWithCutoff',
             'Linnik.harmonic','Linnik.denseSmooth','AddSieve.offDiag','Linnik.smoothJacobi',
             'AddSieve.bound','Counts.Hit.parameter','Linnik.uniform','Counts.rareCountEps',
             'Counts.primeEqualityCountEps','Counts.equalityCount','Counts.rareCount','Counts.primeEqualityCount','Window.realBound',
             'Counts.valid_iff','Counts.equality_iff','IntegralGap.kernel_iff','Stepanov.bound',
             'Records.Input536.prime','Records.Input536.least','Records.Input277.composite',
             'Records.Input536.input','Records.Input536.lengths','Records.Input61.prime','Records.Input61.least',
             *['Records.Input'+d+'.exactRow' for d in ('61','277','536')]]:
    assert name in reported,name
print(len(modules),'modules,',len(reported),'distinct declarations with printed axiom checks')
for script in ('check','records'):
    out=subprocess.check_output([sys.executable,'-B',str(root/(script+'.py'))],text=True)
    if script=='records': assert out==(root/'records.txt').read_text()
    else: assert out.strip().endswith('1206 203 19')
print('Recurrence totals and certificate transcript match.')
