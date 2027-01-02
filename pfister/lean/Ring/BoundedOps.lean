import Ring.GraphLift
import Ring.VectorOps
import Ring.SobolevCoords

noncomputable section
open TemperedDistribution
namespace Dust.Spectral

abbrev Op := Pair →L[ℝ] Pair

structure Action (s t : ℝ) (T : Fields →L[ℝ] Fields) where
  op : Op
  spec : ∀ x, realize t (op x) = T (realize s x)

def action {s t : ℝ} (T : Fields →L[ℝ] Fields)
    (ht : ∀ f, Regular s f → Regular t (T f)) : Action s t T :=
  let h := graph_lift (realize t) (realize_injective t) (T.comp (realize s))
    (fun x => (realize_iff t _).mpr (ht _ (realize_regular s x)))
  ⟨h.choose,h.choose_spec⟩

def inclusion {s t : ℝ} (h : t ≤ s) : Op :=
  (action (s := s) (t := t) (ContinuousLinearMap.id ℝ Fields)
    (fun _ hf => hf.mono h)).op

theorem inclusion_spec {s t : ℝ} (h : t ≤ s) (x : Pair) :
    realize t (inclusion h x) = realize s x :=
  (action (s := s) (t := t) (ContinuousLinearMap.id ℝ Fields)
    (fun _ hf => hf.mono h)).spec x

def qAction (n : ℕ) (s : ℝ) : Action (s-1) s (Qmap n) :=
  action _ (fun _ h => Q_gain n h.1 h.2)

def lAction (s : ℝ) : Action s (s-1) Lmap :=
  action _ (fun _ h => ⟨(h.1.lineDerivOp (m := axes 0)).add (h.2.lineDerivOp (m := axes 1)),
    (h.2.lineDerivOp (m := axes 0)).sub (h.1.lineDerivOp (m := axes 1))⟩)

def sAction (n : ℕ) {s : ℝ} (hs : s ≤ 2*n) : Action 0 s (Smap n) :=
  action _ (fun _ h => ⟨(smooth_gain n h.1).mono (by linarith),
    (smooth_gain n h.2).mono (by linarith)⟩)

theorem reconstruction (n : ℕ) {s : ℝ} (hs : 0 ≤ s) (hn : s ≤ 2*n) (x : Pair) :
    (sAction n hn).op (inclusion hs x) + (qAction n s).op ((lAction s).op x) = x := by
  apply realize_injective s
  rw [map_add, (sAction n hn).spec, inclusion_spec, (qAction n s).spec, (lAction s).spec]
  exact Smap_add_Qmap_Lmap n _

theorem q_compat (n : ℕ) {s t : ℝ} (h : t ≤ s) (x : Pair) :
    inclusion h ((qAction n s).op x) =
      (qAction n t).op (inclusion (show t-1 ≤ s-1 by linarith) x) := by
  apply realize_injective t
  rw [inclusion_spec,(qAction n s).spec,(qAction n t).spec,inclusion_spec]

end Dust.Spectral
