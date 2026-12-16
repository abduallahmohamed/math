"""Create the local coverage table from the exact residue data."""
import json,re
from pathlib import Path
from collections import Counter
from math import prod
from bs4 import BeautifulSoup
D=json.loads(Path('mordell_residual.json').read_text())
assert len(D)==6
def table(head,rows):
    def cell(x):return f'{x:,}' if type(x)==int else str(x)
    return '<div class="wrap"><table><thead><tr>'+''.join(f'<th>{x}</th>' for x in head.split('|'))+'</tr></thead><tbody>'+''.join('<tr>'+''.join(f'<td>{cell(x)}</td>' for x in row)+'</tr>' for row in rows)+'</tbody></table></div>'
totals=[sum(e['combined'][i] for e in D.values()) for i in range(4)]
assert totals==[84564090,21997586,18976724,6169911200]
for a,e in D.items():
    assert sum(e['combined'])==1049241600
    assert e['combined'][0]==len(e['baseMiss'])*prod(map(len,e['extraMiss'].values()))
    assert all(p%840==int(a) for p in e['baseMiss'])
def row(a,k):
    return [a,k[1],k[2],k[3],k[0],f'{100*(1-k[0]/sum(k)):.3f}%']
A=table('p mod 840|Exit only|Other only|Both|Neither|Union',[row(a,e['combined']) for a,e in D.items()]+[row('Total',totals)])
B=table('p mod 840|11|13|17|19|23|31|47',[[a]+[', '.join(map(str,sorted({p%q for p in (e['baseMiss'] if q<20 else e['extraMiss'][str(q)]) if pow(p,q//2,q)==q-1}))) or '—' for q in (11,13,17,19,23,31,47)] for a,e in D.items()])
controls=[]
for s in Path('mordell_sign.log').read_text().splitlines()[1:]:
    a=s.split()[0]
    extra=', '.join(side+q for side,q in re.findall(r"\('([NM])', (\d+),",s) if int(q)>7 and q!="15")
    x,f,Q,p,d,u=map(int,re.findall(r'\d+',s.split('rescued')[1]))
    for v in (x,p):
        assert v%38798760 in D[a]['baseMiss'] and all(v%int(q) in vals for q,vals in D[a]['extraMiss'].items())
    controls.append([a,extra or '—',x,f'({f}, {Q})',p,f'({d}, {u})'])
C=table('p mod 840|Extra rows|Rescued p|Exit (f, Q)|Still missed p|Outside exit (f, Q)',controls)
enhanced=json.loads(Path('six_progress.json').read_text())
lines={
'1':'Six fixed exits refine residues 2 and 10 modulo 19. Each covers part of the remaining prime-power cases.',
'121':'Lean proves the nonsquare cases modulo 13. Of the base misses, 11 are nonsquare modulo 11. The others are squares at all four base primes.',
'169':'At N₃₁, either an ordinary divisor or a signed ratio works whenever a prime factor is a nonsquare modulo 31.',
'289':'The d = 87 construction closes the Z = 2 subcase modulo 551. The partial divisor argument still needs a forced choice.',
'361':'At N₅₉ a nonsquare prime factor suffices. Every nonsquare modulo 59 is covered. Square inputs can also pass this test.',
'529':'Both N₃₁ and M₃₁ have exact factor tests. Every nonsquare modulo 17 has an ordinary exit.'}
expanded=table('p mod 840|Base classes left|Full classes left|Additional argument',[[a,v[0],v[2],lines[a]] for a,v in enhanced['counts'].items()])
page="""<!doctype html><html lang="en"><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>Erdős–Straus · Six prime classes</title>
<style>
body{max-width:1050px;margin:auto;padding:3.2vw;color:#173044;font:16px/1.52 system-ui,sans-serif;background:#fafaf7}
h1,h2{font-family:Georgia,serif;line-height:1.16}h1{font-size:clamp(30px,4vw,48px);max-width:790px;margin:.5em 0}h2{margin:1.5em 0 .4em}
p{max-width:83ch}small,summary,strong{color:#016852}summary{cursor:pointer;font-weight:600}
table{border-collapse:collapse;background:white;width:100%;font-size:14px;font-variant-numeric:tabular-nums}
td,th{text-align:right;border-bottom:1px solid #dfe7e7;padding:8px 10px}th{background:#16465a;color:white}td:first-child{text-align:left;font-weight:650} .latest td:last-child{text-align:left;min-width:220px} output{overflow-wrap:anywhere}
.wrap{overflow:auto}details,section{margin:1em 0;padding:16px;border:1px solid #cddcdb;background:#fff;border-radius:9px}
input{padding:9px;max-width:80%;font-size:17px}output{display:block;padding-top:8px}
code{overflow-wrap:anywhere}a{color:#0a6755}
</style>
<small>ERDŐS–STRAUS &nbsp; / &nbsp; 15 DEC 2026 &nbsp; / &nbsp; LOCAL RESEARCH NOTE</small>
<h1>Which prime classes have a construction?</h1>
<p><strong>Lean verified one full subfamily.</strong> If a positive integer is 121 modulo 840 and is 2, 5, 6, 7, 8 or 11 modulo 13, the nine constructions give three positive denominators and zero error. All six full families remain open.</p>
<p><a href="Class121.lean">Lean source</a> · <a href="class121_lean.log">Axiom check</a> · <a href="initial-condition.md">Research notes</a></p>
<section><label for="p">Check a prime in the six classes &nbsp;</label><input id="p" value="176401" inputmode="numeric"><output id="ans" aria-live="polite"></output><small>The lookup assumes primality. It tests the expanded congruence list. Factor tests can still succeed after a miss.</small></section>
<h2>Current coverage</h2>
<p>Each family starts with 207,360 reduced base classes modulo 232,792,560. The full test uses 388,504,785,715,200 reduced classes per family modulo 489,722,574,152,972,160. The two columns use different moduli. Counts exclude factor tests. They measure formula coverage, not progress toward a universal proof.</p>
<div class="latest">""" + expanded + """</div>
<details><summary>What remains and how to reproduce it</summary>
<p>For each base survivor, intersect the allowed residues at each of 23, 31, 47 and 59 against each base prime 11, 13, 17 and 19. A mixed test uses seven recipes with step dividing 840 times the two primes. Family 1 also gets six fixed pairs in the two indicated classes modulo 19. These tests leave 13,463,487,277,398 classes across all six families. This includes all classes that are squares at every tested prime.</p>
<p>Run <code>nice -n 10 python3 six_certificate.py 176401 6052489 12508609</code> in <code>erdos-straus/research-2026-12-15</code> for exact denominators. To rebuild the counts run <code>mixed_six.py</code> then <code>six_progress.py</code> with Python 3 and assertions enabled. <code>sh class121_lean.sh</code> checks the theorem against the existing compiled Mathlib checkout. No conditional result enters the counts.</p>
</details>
<h2>Earlier four catalogues and their overlap</h2>
<p>An <b>exit</b> is a solution from families 2, 5, 6 or 7. These give zero error for the original controller. <b>Other</b> means families 1, 3 or 4, which give two denominators divisible by the prime. Both kinds solve the fraction equation. The four count columns are disjoint.</p>""" + A + """
<p>In this earlier comparison each row includes 1,049,241,600 reduced classes modulo 1,300,185,246,360. Of the 84,564,090 misses, 49,183,200 are squares at all the primes in this modulus. Mixed formulas using factors from separate catalogues may cover further classes.</p>
<h2>Which nonsquares can still escape?</h2>
<p>If a prime escapes and is a nonsquare modulo a column heading, its residue must appear in that cell. A dash means every nonsquare there is covered. Individual cells are necessary conditions. The lookup above checks their joint restrictions.</p>""" + B + """
<p>For 289 and 529, the base catalogue leaves exactly the squares at 11, 13, 17 and 19. Each has 2,160 such base classes out of 34,560. The statement concerns the union of the two solution types.</p>
<h2>Factor tests beyond these formulas</h2>
<p>In every family, also check N and M at 3, 7 and 15. The extra rows below use the same criterion. A row succeeds exactly when the indicated number has a prime factor with Jacobi symbol −1 modulo its label. Counts above exclude these tests. Both example primes in each row escape the earlier four catalogues. The expanded lookup above covers some of these primes. The first is rescued by a listed test. The second misses those tests but has the displayed solution at another row.</p>""" + C + """
<details><summary>Exact scope and verification</summary>
<p>For label q, N=(p+q)/4 and M=(pq+1)/4. At an exit (f,Q), H=(fQ−1)/4 divides N<sub>f</sub>². The denominators are N<sub>f</sub>, N<sub>f</sub>M<sub>Q</sub>/H and pM<sub>Q</sub>.</p>
<p>Take all seven recipes with their stated step dividing one of 38,798,760, 840·23, 840·31 or 840·47. Fixing the row modulo 840 makes the four remaining residue choices independent by the Chinese remainder theorem. Count flags for both shapes in each block and combine by logical OR. The cross-check counted the same sets by inclusion and exclusion. The Lean proofs in the repository establish the recipes under their hypotheses. This census uses Python with integer arithmetic. No conditional prime-tuple argument enters it.</p>
<p>Run <code>nice -n 10 python3 mordell_witness.py 1009 176401 6966961</code> from the local research folder to obtain example denominators and a negative control. The checkpoint and exact remaining residues are in <code>erdos-straus/research-2026-12-15/initial-condition.md</code> and <code>erdos-straus/research-2026-12-15/mordell_residual.json</code>.</p></details>
<script>const data="""+json.dumps(enhanced,separators=(',',':'))+r""";
function classify(v){
 if(!/^\d+$/.test(v))return 'Enter a positive integer.';
 const x=BigInt(v),a=Number(x%840n),e=data.base[a];
 if(!e)return 'Outside the six classes modulo 840.';
 const mod=m=>Number(x%BigInt(m));
 if(a===121 && [2,5,6,7,8,11].includes(mod(13)))return 'Class 121 · Lean-verified zero-error construction.';
 if(!e.includes(mod(232792560)))return 'Class '+a+' · A base formula applies.';
 for(const [q,block] of Object.entries(data.mixed))
  for(const [t,choices] of Object.entries(block))
   if(!choices[a][mod(t)]?.includes(mod(q)))return 'Class '+a+' · A mixed formula applies at '+q+' and '+t+'.';
 if(a===1 && [2,10].includes(mod(19)) && data.fixed.some(r=>mod(r[2])===r[mod(19)===2?3:4]))return 'Class 1 · A fixed zero-error pair applies.';
 return 'Class '+a+' · Outside the expanded congruence menu. Check the factors.';
}
const input=document.querySelector('#p');
function refresh(){document.querySelector('#ans').textContent=classify(input.value.trim())}
input.addEventListener('input',refresh);refresh();</script></html>"""
s=BeautifulSoup(page,'html.parser')
assert len(s.select('table'))==4 and len(s.select('tbody tr'))==25
assert all(c.get_text(strip=True) for c in s.select('th,td,summary'))
Path('mordell.html').write_text(page)
