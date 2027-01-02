# Stationary dust tori with meridional circulation

**Abduallah Mohamed and Astra6.3 (AI coauthor)**

[aiXiv 2701.01284](https://aixiv.online/abs/2701.01284) · [Paper](ring-proof/ring.pdf) · [LaTeX](ring-proof/ring.tex) · [Full proof](lean/) · [Scope review](lean/target-review.md) · [Audit output](lean/audit.log) · [Simulator](ring-proof/simulator.html)

We give an affirmative answer to [Pfister’s rotating dust star problem](https://aixiv.online/problems/pfisters-rotating-dust-star-problem) when toroidal bodies and meridional circulation are allowed. The particles go around the axis and circulate through the cross-section. Their collective density stays steady. The restricted question with purely circular motion is separate.

The [closing theorem](lean/Ring/Existence.lean) proves [the existence of one star](lean/Ring/Target.lean). The proof covers smooth Einstein dust fields, positive ADM mass and complete dust trajectories. See [AdmFlux](lean/Ring/AdmFlux.lean) for the mass integral. Stability, completeness of arbitrary geodesics and auxiliary asymptotics in the paper lie outside this formal claim. The simulator shows prescribed paths.

[How we built the proof](../playbooks/parallel-proofs.md) · [Reusable worksheet](../playbooks/proof-worksheet.md)

## Reproduce

From the repository root with elan and Python 3.9+ installed, run

```sh
(cd prime-rotations/lean/PrimeRotations && lake exe cache get && lake build)
cd pfister/lean
python3 -m unittest test_verify_audit
./check.sh
```

To build the paper, run `sh build.sh` and `python3 check.py` in ring-proof with pdfLaTeX, Poppler, ReportLab, Pillow and SymPy installed. The source archive contains the required illustration.
