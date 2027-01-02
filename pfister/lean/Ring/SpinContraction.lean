import Ring.SpinSum
noncomputable section
namespace Dust.Spectral
set_option maxHeartbeats 750000
variable {θ : ℝ}

def SpinPair (θ : ℝ) (f g : Index → Index → ℝ) : Prop :=
  ∀ a b, f a b = spinSum θ a (fun i => spinSum θ b (g i))

def SpinTriple (θ : ℝ) (f g : Index → Index → Index → ℝ) : Prop :=
  ∀ a b c, f a b c = spinSum θ a (fun i => spinSum θ b (fun j => spinSum θ c (g i j)))

theorem spinSum_exchange (θ : ℝ) (a b : Index) (f : Index → Index → ℝ) :
    spinSum θ a (fun i => spinSum θ b (f i)) =
      spinSum θ b (fun j => spinSum θ a (fun i => f i j)) := by
  simp only [spinSum,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem spinSum_fin (θ : ℝ) (a : Index) (f : Index → Index → ℝ) :
    (∑ j, spinSum θ a (f j)) = spinSum θ a (fun i => ∑ j, f j i) := by
  simp only [spinSum,Finset.mul_sum]
  rw [Finset.sum_comm]

theorem spinSum_prod (θ : ℝ) (a b : Index) (f g : Index → ℝ) :
    spinSum θ a f * spinSum θ b g =
      spinSum θ a (fun i => spinSum θ b (fun j => f i * g j)) := by
  simp only [spinSum,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

variable {A B C D : Index → Index → ℝ}
theorem SpinPair.flip (h : SpinPair θ A B) :
    SpinPair θ (fun a b => A b a) (fun i j => B j i) := by
  intro a b
  exact (h b a).trans (spinSum_exchange θ b a B)

theorem SpinPair.add (h : SpinPair θ A B) (k : SpinPair θ C D) :
    SpinPair θ (fun a b => A a b + C a b) (fun a b => B a b + D a b) := by
  intro a b
  simp only [h a b,k a b,spinSum,mul_add,Finset.sum_add_distrib]

theorem SpinPair.sub (h : SpinPair θ A B) (k : SpinPair θ C D) :
    SpinPair θ (fun a b => A a b - C a b) (fun a b => B a b - D a b) := by
  intro a b
  simp only [h a b,k a b,spinSum,mul_sub,Finset.sum_sub_distrib]

theorem SpinPair.half (h : SpinPair θ A B) :
    SpinPair θ (fun a b => A a b / 2) (fun a b => B a b / 2) := by
  intro a b
  simp only [h a b,spinSum,← mul_div_assoc,← Finset.sum_div]

variable {f g u v : Index → Index → Index → ℝ}
theorem SpinTriple.first (h : SpinTriple θ f g) :
    SpinTriple θ (fun a b c => f b a c) (fun i j k => g j i k) := by
  intro a b c
  exact (h b a c).trans (spinSum_exchange θ b a (fun i j => spinSum θ c (g i j)))

theorem SpinTriple.last (h : SpinTriple θ f g) :
    SpinTriple θ (fun a b c => f a c b) (fun i j k => g i k j) := by
  intro a b c
  refine (h a c b).trans ?_
  exact congrArg (spinSum θ a) (funext fun i => spinSum_exchange θ c b (g i))

theorem SpinTriple.contract (h : SpinTriple θ f g) (k : SpinTriple θ u v) :
    SpinPair θ (fun b c => ∑ i, ∑ j, f i j b * u i j c)
      (fun b c => ∑ i, ∑ j, g i j b * v i j c) := by
  intro b c
  dsimp only
  unfold SpinTriple at h k
  rw [Finset.sum_comm]
  simp only [h,k,spinSum_dot]
  rw [Finset.sum_comm]
  simp only [spinSum_dot]
  simp only [spinSum_prod,spinSum_fin]

theorem SpinTriple.dot (h : SpinTriple θ f g) {p q : Index → ℝ}
    (hp : ∀ i, p i = spinSum θ i q) :
    SpinPair θ (fun b c => ∑ i, f i b c * p i)
      (fun b c => ∑ i, g i b c * q i) := by
  intro b c
  unfold SpinTriple at h
  simp only [h,hp,spinSum_dot]
  have aux (a : Index) (w : Index → ℝ) (z : ℝ) :
      spinSum θ a w * z = spinSum θ a (fun i => w i * z) := by
    simp only [spinSum,Finset.sum_mul,mul_assoc]
  simp only [aux,spinSum_fin]

theorem SpinTriple.traceDot (h : SpinTriple θ f g) (k : SpinTriple θ u v) :
    SpinPair θ (fun b c => ∑ i, ∑ j, f i i j * u j b c)
      (fun b c => ∑ i, ∑ j, g i i j * v j b c) := by
  unfold SpinTriple at h
  have ht (j : Index) : (∑ i, f i i j) = spinSum θ j (fun l => ∑ i, g i i l) := by
    simp only [h,spinSum_trace,spinSum_fin]
  have aux (w z : Index → Index → Index → ℝ) (b c : Index) :
      (∑ i, ∑ j, w i i j * z j b c) = ∑ j, z j b c * ∑ i, w i i j := by
    rw [Finset.sum_comm]
    simp only [Finset.sum_mul,mul_comm (z _ _ _)]
  simp only [aux]
  exact k.dot ht

end Dust.Spectral
