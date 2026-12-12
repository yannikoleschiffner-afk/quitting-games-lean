import QuittingGames.Interfaces

/-!
# A smooth potential when hazard is bounded
Paper: Section 3.3, Proposition 3.8 (splitting, supremum over chains, Bellman inequality,
mollification).
-/

open Finset

noncomputable section

namespace QG

variable {n : ℕ}

namespace PotentialAux

variable {G : Game n} {η r : ℝ}

lemma joinErr_eq (C : G.Chain η r) :
    C.joinErr = ∑ j ∈ range (C.m - 1), ‖C.v j - C.u (j + 1)‖ := by
  simp [Game.Chain.joinErr, sum_Ico_eq_sum_range, add_comm]

def take (C : G.Chain η r) (k : ℕ) (hk : 0 < k) (hkm : k ≤ C.m) : G.Chain η r :=
  { C with
    m := k
    hm := hk
    hw := fun j hj => C.hw j (by omega)
    hp := fun j hj => C.hp j (by omega)
    hz := fun j hj => C.hz j (by omega) }

def drop (C : G.Chain η r) (k : ℕ) (hkm : k < C.m) : G.Chain η r where
  m := C.m - k
  hm := Nat.sub_pos_of_lt hkm
  w j := C.w (k + j)
  p j := C.p (k + j)
  z j := C.z (k + j)
  hw j hj := C.hw _ (by omega)
  hp j hj := C.hp _ (by omega)
  hz j hj := C.hz _ (by omega)

/-- Prepend a stage `(w, p, z)` at index `0` (the latest calendar stage). -/
def cons (C : G.Chain η r) (w p z : Vec n) (hw : w ∈ G.K η) (hp : p ∈ G.E w) (hz : ‖z‖ ≤ r) :
    G.Chain η r where
  m := C.m + 1
  hm := C.m.succ_pos
  w := fun | 0 => w | j + 1 => C.w j
  p := fun | 0 => p | j + 1 => C.p j
  z := fun | 0 => z | j + 1 => C.z j
  hw := fun | 0, _ => hw | j + 1, hj => C.hw j (by omega)
  hp := fun | 0, _ => hp | j + 1, hj => C.hp j (by omega)
  hz := fun | 0, _ => hz | j + 1, hj => C.hz j (by omega)

lemma take_add_drop_hazardSum (C : G.Chain η r) (k : ℕ) (hk : 0 < k) (hkm : k < C.m) :
    C.hazardSum = (take C k hk hkm.le).hazardSum + (drop C k hkm).hazardSum := by
  unfold Game.Chain.hazardSum
  conv_lhs => rw [show C.m = k + (C.m - k) by omega]
  rw [sum_range_add]
  rfl

lemma joinErr_split (C : G.Chain η r) (k : ℕ) (hkm : k < C.m) :
    C.joinErr = (∑ j ∈ range k, ‖C.v j - C.u (j + 1)‖) + (drop C k hkm).joinErr := by
  rw [joinErr_eq, joinErr_eq, show C.m - 1 = k + ((drop C k hkm).m - 1) from by
    show C.m - 1 = k + (C.m - k - 1); omega, sum_range_add]
  rfl

/-- Splitting (greedy blocks): every chain has `T ≤ H + (H/e) E`. -/
theorem split {e H : ℝ} (hH : 0 ≤ H) (he : 0 < e)
    (hbound : ∀ C : G.Chain η r, C.joinErr ≤ e → C.hazardSum ≤ H) :
    ∀ C : G.Chain η r, C.hazardSum ≤ H + H / e * C.joinErr := by
  have hL : 0 ≤ H / e := div_nonneg hH he.le
  suffices h : ∀ m, ∀ C : G.Chain η r, C.m = m → C.hazardSum ≤ H + H / e * C.joinErr from
    fun C => h _ C rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro C hCm
  have hJ : 0 ≤ C.joinErr := sum_nonneg fun _ _ => norm_nonneg _
  by_cases hE : C.joinErr ≤ e
  · linarith [hbound C hE, mul_nonneg hL hJ]
  push Not at hE
  set S : ℕ → ℝ := fun k => ∑ j ∈ range k, ‖C.v j - C.u (j + 1)‖ with hS
  have hlast : e < S (C.m - 1) := lt_of_lt_of_eq hE (joinErr_eq C)
  classical
  have hex : ∃ k, e < S k := ⟨_, hlast⟩
  set k := Nat.find hex
  have hk1 : e < S k := Nat.find_spec hex
  have hk0 : 0 < k := Nat.pos_of_ne_zero fun h => by
    rw [h] at hk1; simp [hS] at hk1; linarith
  have hkm : k < C.m := by have := Nat.find_min' hex hlast; have := C.hm; omega
  have hP : (take C k hk0 hkm.le).hazardSum ≤ H := hbound _ (by
    rw [joinErr_eq]; exact not_lt.1 (Nat.find_min hex (show k - 1 < k by omega)))
  have hQ := ih (C.m - k) (by omega) (drop C k hkm) rfl
  have h1 : H / e * e = H := div_mul_cancel₀ H he.ne'
  have h2 : H / e * e ≤ H / e * S k := mul_le_mul_of_nonneg_left hk1.le hL
  rw [take_add_drop_hazardSum C k hk0 hkm, joinErr_split C k hkm, mul_add]
  linarith

def val (L : ℝ) (x : Vec n) (C : G.Chain η r) : ℝ :=
  C.hazardSum - L * C.joinErr - L * ‖x - C.u 0‖

def U (G : Game n) (η r L : ℝ) (x : Vec n) : ℝ := ⨆ C : G.Chain η r, val L x C

section
variable {e H : ℝ} (hH : 0 ≤ H) (he : 0 < e)
  (hbound : ∀ C : G.Chain η r, C.joinErr ≤ e → C.hazardSum ≤ H)
include hH he hbound

lemma bdd (x : Vec n) : BddAbove (Set.range fun C : G.Chain η r => val (H / e) x C) := by
  refine ⟨H, ?_⟩
  rintro _ ⟨C, rfl⟩
  have := split hH he hbound C
  have : 0 ≤ H / e * ‖x - C.u 0‖ := mul_nonneg (div_nonneg hH he.le) (norm_nonneg _)
  unfold val
  linarith

lemma U_le_add [Nonempty (G.Chain η r)] (x y : Vec n) :
    U G η r (H / e) x ≤ U G η r (H / e) y + H / e * dist x y := by
  unfold U
  refine ciSup_le fun C => ?_
  have h1 : ‖y - C.u 0‖ ≤ ‖x - C.u 0‖ + dist x y := by
    rw [dist_eq_norm]
    calc ‖y - C.u 0‖ = ‖(x - C.u 0) - (x - y)‖ := by congr 1; abel
      _ ≤ ‖x - C.u 0‖ + ‖x - y‖ := norm_sub_le _ _
  have := mul_le_mul_of_nonneg_left h1 (div_nonneg hH he.le)
  have := le_ciSup (bdd hH he hbound y) C
  unfold val at *
  linarith

lemma bellman [Nonempty (G.Chain η r)] (w p z : Vec n) (hw : w ∈ G.K η) (hp : p ∈ G.E w)
    (hz : ‖z‖ ≤ r) : hazard p + U G η r (H / e) (G.Y w p + z) ≤ U G η r (H / e) (w + z) := by
  unfold U
  suffices (⨆ C : G.Chain η r, val (H / e) (G.Y w p + z) C) ≤
      (⨆ C : G.Chain η r, val (H / e) (w + z) C) - hazard p by linarith
  refine ciSup_le fun C => ?_
  have h := le_ciSup (bdd hH he hbound (w + z)) (cons C w p z hw hp hz)
  have h1 : (cons C w p z hw hp hz).hazardSum = hazard p + C.hazardSum := by
    unfold Game.Chain.hazardSum
    show ∑ j ∈ range (C.m + 1), _ = _
    rw [sum_range_succ', add_comm]
    rfl
  have h2 : (cons C w p z hw hp hz).joinErr = ‖G.Y w p + z - C.u 0‖ + C.joinErr := by
    rw [joinErr_eq, joinErr_eq,
      show (cons C w p z hw hp hz).m - 1 = (C.m - 1) + 1 from by
        show C.m + 1 - 1 = C.m - 1 + 1; have := C.hm; omega, sum_range_succ', add_comm]
    rfl
  have hv : val (H / e) (w + z) (cons C w p z hw hp hz) =
      hazard p + val (H / e) (G.Y w p + z) C := by
    unfold val
    rw [h1, h2, show (cons C w p z hw hp hz).u 0 = w + z from rfl, sub_self, norm_zero]
    ring
  linarith

end

end PotentialAux

open PotentialAux MeasureTheory in
/-- Proposition 3.8: bounded hazard gives a `C¹` potential `V` with `Drop η V`. -/
theorem Game.potential (G : Game n) (hO : G.OneShotFacts) (hne : ∀ w, (G.E w).Nonempty)
    (η : ℝ) (hη : 0 ≤ η) (r e H : ℝ) (hr : 0 < r) (he : 0 < e)
    (hbound : ∀ C : G.Chain η r, C.joinErr ≤ e → C.hazardSum ≤ H) :
    ∃ V : Vec n → ℝ, ContDiff ℝ 1 V ∧ G.Drop η V := by
  have hK : (fun _ => G.B : Vec n) ∈ G.K η := fun i =>
    ⟨by have := (hO.mu_bounds i).2; linarith [hO.B_ge_one], le_rfl⟩
  obtain ⟨p₀, hp₀⟩ := hne (fun _ => G.B)
  let C₀ : G.Chain η r :=
    { m := 1, hm := Nat.one_pos, w := fun _ => fun _ => G.B, p := fun _ => p₀, z := fun _ => 0
      hw := fun _ _ => hK, hp := fun _ _ => hp₀, hz := fun _ _ => by simp [hr.le] }
  have : Nonempty (G.Chain η r) := ⟨C₀⟩
  have hH : 0 ≤ H := by
    have h := hbound C₀ (by simp [Game.Chain.joinErr, C₀, he.le])
    have := (hO.hazard_mem p₀ (hO.E_mixed _ p₀ hp₀)).1
    simp [Game.Chain.hazardSum, C₀] at h
    linarith
  set Uf : Vec n → ℝ := U G η r (H / e) with hUf
  have hUc : Continuous Uf :=
    (LipschitzWith.of_le_add_mul' (H / e) (fun x y => U_le_add hH he hbound x y)).continuous
  let φ : ContDiffBump (0 : Vec n) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let ψ : Vec n → ℝ := φ.normed volume
  refine ⟨convolution ψ Uf (ContinuousLinearMap.lsmul ℝ ℝ) volume,
    φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed
      hUc.locallyIntegrable, fun w hw p hp => ?_⟩
  have hint : ∀ x : Vec n, Integrable (fun t => ψ t * Uf (x - t)) volume := fun x =>
    (φ.continuous_normed.mul (hUc.comp (continuous_const.sub continuous_id))
      ).integrable_of_hasCompactSupport (φ.hasCompactSupport_normed.mul_right)
  simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  rw [← integral_sub (hint w) (hint _)]
  calc hazard p = ∫ t, ψ t * hazard p := by
        rw [integral_mul_const, φ.integral_normed, one_mul]
    _ ≤ ∫ t, (ψ t * Uf (w - t) - ψ t * Uf (G.Y w p - t)) := by
        refine integral_mono (φ.integrable_normed.mul_const _) ((hint w).sub (hint _)) fun t => ?_
        show ψ t * hazard p ≤ ψ t * Uf (w - t) - ψ t * Uf (G.Y w p - t)
        by_cases ht : ψ t = 0
        · simp [ht]
        · have hts : t ∈ Function.support ψ := ht
          rw [φ.support_normed_eq, Metric.mem_ball, dist_zero_right] at hts
          have hb := bellman hH he hbound w p (-t) hw hp (by rw [norm_neg]; exact hts.le)
          simp only [← sub_eq_add_neg] at hb
          rw [← mul_sub]
          exact mul_le_mul_of_nonneg_left (by linarith) (φ.nonneg_normed t)

end QG
