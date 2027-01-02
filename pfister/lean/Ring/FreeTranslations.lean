import Ring.FreeTrace
noncomputable section
open Dust.Finite Dust.Clock Filter Topology Set
open scoped ContDiff
namespace Dust.Spectral.Spatial
open ForceLevels
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
variable {a b : ℝ}

theorem free_translations (ba : 1 < a-1) (bb : 1 < b-1) (h : b ≤ a)
    (hab : a = b+1) (hb' : 3 < b) {U G : XY → XY} :
    let ha : 1 < a := by linarith
    let hb : 1 < b := by linarith
    ∀ (u : DiskVector ha), EqOn U (vectorValue ha u) (closedRegion 2) →
    ∀ {D}, FreeForce ba bb h D U G → HasTranslations ha hb h D U G := by
  intro ha hb u he D hf k ho w hw
  obtain ⟨f,g,hread,hs⟩ := hf
  obtain ⟨B,A,hB,hA,hL,hV⟩ := velocity_trace ha hb h hab hb' k ho
  obtain ⟨hr,hu,hu'⟩ := ho
  obtain ⟨X,Y,hX,hY,_,_,hi,hx,hy,hxw,hyw⟩ :=
    force_inputs k ba bb h hab (hr:=hr) (by push_cast; linarith) hu u he
  let Q := fun p => (X p,B p)
  let R := fun p => (Y p,A p)
  have ht : ∀ᶠ p in 𝓝 (0:XY), FreeTrace bb U p (Q p) ∧ FreeTrace ba U p (R p) := by
    have hn : ∀ᶠ p in 𝓝 (0:XY), rad p < 1/2 :=
      rad_cont.continuousAt.eventually (gt_mem_nhds (by norm_num [rad] : rad 0 < 1/2))
    filter_upwards [hn,hV] with p hp hv
    exact ⟨⟨hx p,hxw p hp.le,fun x hx' => (hv x hx').1⟩,
      ⟨hy p,hyw p hp.le,fun x hx' => (hv x hx').2⟩⟩
  obtain ⟨hf,hg,hc,hd⟩ := hs _ _ ht.self_of_nhds.1 ht.self_of_nhds.2
  obtain ⟨z,hz,hdz⟩ := hd w hw.1
  have hv := velocity_split ha hb h hab hb' k (U:=U) ⟨hr,hu,hu'⟩ hw hB
    (fun x hh => hV.mono fun p hp => (hp x ((arc_disk (r:=2) (by norm_num)).mpr hh.le)).1) z hz
  have hsplit := force_split ba bb h k hX hxw U hx w hw B hB z hv
  refine ⟨Translation.ofSmooth (g:=Q) (r:=R) (j:=freeLower ba bb h)
    hf hg (hX.prodMk hB).contDiffAt (hY.prodMk hA).contDiffAt ?_ hc ?_ hsplit hdz⟩
  · filter_upwards [hi] with p hp
    exact Prod.ext hp.symm (hL p).symm
  intro x ha'
  filter_upwards [hread x ha',ht] with p hp ht'
  exact hp _ ht'.1

end Dust.Spectral.Spatial
