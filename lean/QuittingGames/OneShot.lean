import QuittingGames.Interfaces

/-!
# One-shot facts (contract `OneShotFacts`)
Paper: Sections 2–4 (equations (affine), (eqpayoff); Lemmas 3.1, 3.2, 3.4, 4.2; the solo stage of
Lemma 4.3). The expansion in odds ratios is used only to compute the stage where one rival quits.
-/

open Finset Filter Topology

noncomputable section

namespace QG

variable {n : ℕ}

namespace OneShotAux

lemma sum_filter_nonempty (s : Finset (Fin n)) (g : Finset (Fin n) → ℝ) :
    ∑ T ∈ s.powerset.filter (·.Nonempty), g T = ∑ T ∈ s.powerset, g T - g ∅ := by
  have : s.powerset.filter (·.Nonempty) = s.powerset.erase ∅ := by
    ext; simp only [mem_filter, mem_erase, ← Finset.ne_empty_iff_nonempty, and_comm]
  rw [this]
  exact eq_sub_of_add_eq (Finset.sum_erase_add _ _ (Finset.empty_mem_powerset s))

lemma sum_rivalProb (p : Vec n) (i : Fin n) :
    ∑ T ∈ (univ.erase i).powerset, rivalProb p i T = 1 := by
  unfold rivalProb
  rw [← Finset.prod_add]
  simp

lemma sum_rivalProb_nonempty (p : Vec n) (i : Fin n) :
    ∑ T ∈ (univ.erase i).powerset.filter (·.Nonempty), rivalProb p i T = rivalQ p i := by
  rw [sum_filter_nonempty, sum_rivalProb, rivalQ]
  simp [rivalProb]

lemma probSet_sum_nonempty (p : Vec n) :
    ∑ S ∈ univ.filter (·.Nonempty), probSet p S = hazard p := by
  have : ∑ S : Finset (Fin n), probSet p S = 1 := by
    unfold probSet
    rw [← Finset.powerset_univ, ← Finset.prod_add]
    simp
  rw [← Finset.powerset_univ, sum_filter_nonempty, Finset.powerset_univ, this]
  simp [probSet, hazard, contProb]

lemma prodmix {p : Vec n} (hp : IsMixed p) (s t : Finset (Fin n)) :
    0 ≤ (∏ j ∈ s, p j) * ∏ j ∈ t, (1 - p j) :=
  mul_nonneg (Finset.prod_nonneg fun j _ => (hp j).1)
    (Finset.prod_nonneg fun j _ => sub_nonneg.2 (hp j).2)

lemma abs_wsum_le {ι : Type*} (s : Finset ι) (w f : ι → ℝ) (hw : ∀ x ∈ s, 0 ≤ w x) (C : ℝ)
    (hf : ∀ x ∈ s, |f x| ≤ C) : |∑ x ∈ s, w x * f x| ≤ C * ∑ x ∈ s, w x := by
  calc |∑ x ∈ s, w x * f x| ≤ ∑ x ∈ s, |w x * f x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x ∈ s, C * w x := Finset.sum_le_sum fun x hx => by
        rw [abs_mul, abs_of_nonneg (hw x hx), mul_comm C]
        exact mul_le_mul_of_nonneg_left (hf x hx) (hw x hx)
    _ = _ := (Finset.mul_sum ..).symm

lemma prod01 {p : Vec n} (hp : IsMixed p) (s : Finset (Fin n)) :
    0 ≤ ∏ j ∈ s, (1 - p j) ∧ ∏ j ∈ s, (1 - p j) ≤ 1 :=
  ⟨Finset.prod_nonneg fun j _ => sub_nonneg.2 (hp j).2,
    Finset.prod_le_one₀ (fun j _ => sub_nonneg.2 (hp j).2) fun j _ => by linarith [(hp j).1]⟩
lemma rivalQ_mem' {p : Vec n} (hp : IsMixed p) (i : Fin n) :
    0 ≤ rivalQ p i ∧ rivalQ p i ≤ 1 := by
  have := prod01 hp (univ.erase i)
  unfold rivalQ
  constructor <;> linarith

lemma contProb_split' (p : Vec n) (i : Fin n) : contProb p = (1 - p i) * (1 - rivalQ p i) := by
  unfold contProb rivalQ
  rw [sub_sub_cancel, ← Finset.mul_prod_erase univ (fun j => 1 - p j) (mem_univ i)]
lemma hazard_mem' {p : Vec n} (hp : IsMixed p) : 0 ≤ hazard p ∧ hazard p ≤ 1 := by
  have := prod01 hp univ
  unfold hazard contProb
  constructor <;> linarith

lemma rivalQ_le_hazard' {p : Vec n} (hp : IsMixed p) (i : Fin n) : rivalQ p i ≤ hazard p := by
  have hq := rivalQ_mem' hp i
  unfold hazard
  rw [contProb_split' p i]
  nlinarith [(hp i).1, (hp i).2]

lemma probSet_sub (p : Vec n) (i : Fin n) {T : Finset (Fin n)} (hT : T ⊆ univ.erase i) :
    probSet p T = (1 - p i) * rivalProb p i T := by
  have hiT : i ∉ T := fun h => Finset.notMem_erase i univ (hT h)
  have hs : (univ \ T : Finset (Fin n)) = insert i ((univ.erase i) \ T) := by
    ext j; by_cases hj : j = i <;> simp [hj, hiT]
  have hi : i ∉ (univ.erase i) \ T := fun h => Finset.notMem_erase i univ (Finset.mem_sdiff.1 h).1
  unfold probSet rivalProb
  rw [hs, Finset.prod_insert hi]
  ring

lemma probSet_insert (p : Vec n) (i : Fin n) {T : Finset (Fin n)} (hT : T ⊆ univ.erase i) :
    probSet p (insert i T) = p i * rivalProb p i T := by
  have hiT : i ∉ T := fun h => Finset.notMem_erase i univ (hT h)
  have hs : (univ \ insert i T : Finset (Fin n)) = (univ.erase i) \ T := by
    ext j; by_cases hj : j = i <;> simp [hj]
  unfold probSet rivalProb
  rw [hs, Finset.prod_insert hiT]
  ring

lemma stagePay_decomp (G : Game n) (p : Vec n) (i : Fin n) :
    G.stagePay p i = p i * G.quitPay p i + (1 - p i) * G.contTerm p i := by
  unfold Game.stagePay Game.quitPay Game.contTerm
  rw [← Finset.powerset_univ, sum_filter_nonempty, sum_filter_nonempty,
    ← Finset.insert_erase (mem_univ i), Finset.erase_insert (Finset.notMem_erase i univ),
    Finset.sum_powerset_insert (Finset.notMem_erase i univ), probSet_sub p i (empty_subset _)]
  have h1 : ∑ T ∈ (univ.erase i).powerset, probSet p T * G.r T i =
      (1 - p i) * ∑ T ∈ (univ.erase i).powerset, rivalProb p i T * G.r T i := by
    rw [Finset.mul_sum]
    exact sum_congr rfl fun T hT => by rw [probSet_sub p i (mem_powerset.1 hT), mul_assoc]
  have h2 : ∑ T ∈ (univ.erase i).powerset, probSet p (insert i T) * G.r (insert i T) i =
      p i * ∑ T ∈ (univ.erase i).powerset, rivalProb p i T * G.r (insert i T) i := by
    rw [Finset.mul_sum]
    exact sum_congr rfl fun T hT => by rw [probSet_insert p i (mem_powerset.1 hT), mul_assoc]
  rw [h1, h2]
  ring

lemma Y_decomp' (G : Game n) (w p : Vec n) (i : Fin n) :
    G.Y w p i = p i * G.quitPay p i + (1 - p i) * G.contPay w p i := by
  unfold Game.Y Game.contPay
  rw [stagePay_decomp, contProb_split' p i]
  ring

lemma upd (p : Vec n) (i : Fin n) (t : ℝ) {j : Fin n} (hj : j ∈ univ.erase i) :
    Function.update p i t j = p j := Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _

lemma rivalProb_update (p : Vec n) (i : Fin n) (t : ℝ) {T : Finset (Fin n)}
    (hT : T ⊆ univ.erase i) : rivalProb (Function.update p i t) i T = rivalProb p i T := by
  unfold rivalProb
  congr 1
  · exact Finset.prod_congr rfl fun j hj => upd p i t (hT hj)
  · exact Finset.prod_congr rfl fun j hj => by rw [upd p i t (mem_sdiff.1 hj).1]

lemma quitPay_update (G : Game n) (p : Vec n) (i : Fin n) (t : ℝ) :
    G.quitPay (Function.update p i t) i = G.quitPay p i :=
  sum_congr rfl fun T hT => by rw [rivalProb_update p i t (mem_powerset.1 hT)]
lemma contTerm_update (G : Game n) (p : Vec n) (i : Fin n) (t : ℝ) :
    G.contTerm (Function.update p i t) i = G.contTerm p i :=
  sum_congr rfl fun T hT => by
    rw [rivalProb_update p i t (mem_powerset.1 (mem_filter.1 hT).1)]

lemma rivalQ_update (p : Vec n) (i : Fin n) (t : ℝ) :
    rivalQ (Function.update p i t) i = rivalQ p i := by
  unfold rivalQ
  rw [Finset.prod_congr rfl fun j hj => by rw [upd p i t hj]]

lemma B_ge_one' (G : Game n) : 1 ≤ G.B := by
  unfold Game.B
  have h3 : 0 ≤ ∑ S : Finset (Fin n), ∑ i, |G.r S i| := by positivity
  have h4 : 0 ≤ ∑ i, |G.c i| := by positivity
  linarith

lemma r_bound' (G : Game n) (S : Finset (Fin n)) (i : Fin n) : |G.r S i| ≤ G.B - 1 := by
  have h1 := Finset.single_le_sum (f := fun i' => |G.r S i'|) (fun _ _ => abs_nonneg _) (mem_univ i)
  have h2 := Finset.single_le_sum (f := fun S' => ∑ i', |G.r S' i'|) (fun _ _ => by positivity)
    (mem_univ S)
  have h3 : 0 ≤ ∑ i, |G.c i| := by positivity
  unfold Game.B
  linarith

lemma c_bound' (G : Game n) (i : Fin n) : |G.c i| ≤ G.B - 1 := by
  have h1 := Finset.single_le_sum (f := fun i' => |G.c i'|) (fun _ _ => abs_nonneg _) (mem_univ i)
  have h3 : 0 ≤ ∑ S : Finset (Fin n), ∑ i, |G.r S i| := by positivity
  unfold Game.B
  linarith

lemma quitPay_bound' (G : Game n) {p : Vec n} (hp : IsMixed p) (i : Fin n) :
    |G.quitPay p i| ≤ G.B - 1 := by
  have := abs_wsum_le (univ.erase i).powerset (rivalProb p i) (fun T => G.r (insert i T) i)
    (fun T _ => prodmix hp _ _) (G.B - 1) (fun T _ => r_bound' G _ _)
  rwa [sum_rivalProb, mul_one] at this

lemma contTerm_bound' (G : Game n) {p : Vec n} (hp : IsMixed p) (i : Fin n) :
    |G.contTerm p i| ≤ (G.B - 1) * rivalQ p i := by
  have := abs_wsum_le ((univ.erase i).powerset.filter (·.Nonempty)) (rivalProb p i) (fun T => G.r T i)
    (fun T _ => prodmix hp _ _) (G.B - 1) (fun T _ => r_bound' G _ _)
  rwa [sum_rivalProb_nonempty] at this

lemma stagePay_bound' (G : Game n) {p : Vec n} (hp : IsMixed p) (i : Fin n) :
    |G.stagePay p i| ≤ (G.B - 1) * hazard p := by
  have := abs_wsum_le (univ.filter (·.Nonempty)) (probSet p) (fun S => G.r S i)
    (fun S _ => prodmix hp _ _) (G.B - 1) (fun S _ => r_bound' G _ _)
  rwa [probSet_sum_nonempty] at this

lemma Y_eq_max' (G : Game n) (w p : Vec n) (hp : p ∈ G.E w) (i : Fin n) :
    G.Y w p i = max (G.quitPay p i) (G.contPay w p i) := by
  obtain ⟨hm, hE⟩ := hp
  have h1 := (hE i).1
  have h2 := (hE i).2
  rw [Y_decomp']
  unfold Game.gain at h1 h2
  rcases (hm i).1.lt_or_eq with hpos | hzero
  · rcases (hm i).2.lt_or_eq with hlt | hone
    · have := h1 hpos; have := h2 hlt
      rw [show G.quitPay p i = G.contPay w p i by linarith, max_self]; ring
    · have := h1 hpos
      rw [hone, max_eq_left (by linarith)]; ring
  · have := h2 (by rw [← hzero]; norm_num)
    rw [← hzero, max_eq_right (by linarith)]; ring

lemma pw_insert (x : Fin n → ℝ) (f : Finset (Fin n) → ℝ) {a : Fin n} {U : Finset (Fin n)}
    (ha : a ∉ U) : ∑ T ∈ (insert a U).powerset, (∏ j ∈ T, x j) * f T =
      ∑ T ∈ U.powerset, (∏ j ∈ T, x j) * f T +
        x a * ∑ T ∈ U.powerset, (∏ j ∈ T, x j) * f (insert a T) := by
  rw [Finset.sum_powerset_insert ha, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun T hT => ?_
  rw [Finset.prod_insert fun h => ha (Finset.mem_powerset.1 hT h)]; ring

lemma expand0 (x : Fin n → ℝ) (C : ℝ) (U : Finset (Fin n)) :
    ∀ f : Finset (Fin n) → ℝ, (∀ j ∈ U, 0 ≤ x j) → (∀ T, |f T| ≤ C) →
    |∑ T ∈ U.powerset, (∏ j ∈ T, x j) * f T - f ∅| ≤ C * (∏ j ∈ U, (1 + x j) - 1) := by
  induction U using Finset.induction_on with
  | empty => intro f _ _; simp
  | insert a U ha ih =>
    intro f hx hf
    have hxa : 0 ≤ x a := hx a (mem_insert_self a U)
    have hxU : ∀ j ∈ U, 0 ≤ x j := fun j hj => hx j (mem_insert_of_mem hj)
    have h1 := ih f hxU hf
    have h2 := ih (fun T => f (insert a T)) hxU (fun T => hf _)
    have h3 := hf (insert a ∅)
    rw [pw_insert x f ha, Finset.prod_insert ha]
    set S2 := ∑ T ∈ U.powerset, (∏ j ∈ T, x j) * f (insert a T)
    set P := ∏ j ∈ U, (1 + x j)
    rw [abs_le] at *
    constructor <;> nlinarith [mul_nonneg hxa (by linarith : 0 ≤ S2 + C * P),
      mul_nonneg hxa (by linarith : 0 ≤ C * P - S2)]

lemma expand1 (x : Fin n → ℝ) (C : ℝ) (U : Finset (Fin n)) :
    ∀ f : Finset (Fin n) → ℝ, (∀ j ∈ U, 0 ≤ x j) → (∀ T, |f T| ≤ C) →
    |∑ T ∈ U.powerset, (∏ j ∈ T, x j) * f T - f ∅ - ∑ j ∈ U, x j * f {j}| ≤
      C * (∏ j ∈ U, (1 + x j) - 1 - ∑ j ∈ U, x j) := by
  induction U using Finset.induction_on with
  | empty => intro f _ _; simp
  | insert a U ha ih =>
    intro f hx hf
    have hxa : 0 ≤ x a := hx a (mem_insert_self a U)
    have hxU : ∀ j ∈ U, 0 ≤ x j := fun j hj => hx j (mem_insert_of_mem hj)
    have h1 := ih f hxU hf
    have h2 := expand0 x C U (fun T => f (insert a T)) hxU (fun T => hf _)
    rw [Finset.insert_empty] at h2
    rw [pw_insert x f ha, Finset.prod_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
    set S2 := ∑ T ∈ U.powerset, (∏ j ∈ T, x j) * f (insert a T)
    set P := ∏ j ∈ U, (1 + x j)
    rw [abs_le] at *
    constructor <;> nlinarith [mul_nonneg hxa (by linarith : 0 ≤ S2 - f {a} + C * (P - 1)),
      mul_nonneg hxa (by linarith : 0 ≤ C * (P - 1) - (S2 - f {a}))]

/-- `x_j = p_j/(1-p_j)`, `ρ_i = ∏_{j≠i}(1-p_j)`, `Pod_i = ∏_{j≠i}(1+x_j)`, `sig_i = ∑_{j≠i} x_j`,
`fA_i(T) = r_i(T)` (`0` at `∅`), `Aodd_i = A_i/ρ_i`, `Qodd_i = b_i/ρ_i`. -/
def odds (p : Vec n) : Vec n := fun j => p j / (1 - p j)
def rho (p : Vec n) (i : Fin n) : ℝ := ∏ j ∈ univ.erase i, (1 - p j)
def Pod (p : Vec n) (i : Fin n) : ℝ := ∏ j ∈ univ.erase i, (1 + odds p j)
def sig (p : Vec n) (i : Fin n) : ℝ := ∑ j ∈ univ.erase i, odds p j
def fA (G : Game n) (i : Fin n) (T : Finset (Fin n)) : ℝ := if T.Nonempty then G.r T i else 0
def Aodd (G : Game n) (p : Vec n) (i : Fin n) : ℝ :=
  ∑ T ∈ (univ.erase i).powerset, (∏ j ∈ T, odds p j) * fA G i T
def Qodd (G : Game n) (p : Vec n) (i : Fin n) : ℝ :=
  ∑ T ∈ (univ.erase i).powerset, (∏ j ∈ T, odds p j) * G.r (insert i T) i

lemma rivalProb_odds (p : Vec n) (i : Fin n) (hp : ∀ j ∈ univ.erase i, p j < 1)
    {T : Finset (Fin n)} (hT : T ⊆ univ.erase i) :
    rivalProb p i T = rho p i * ∏ j ∈ T, odds p j := by
  unfold rivalProb rho odds
  rw [← Finset.prod_sdiff hT, Finset.prod_div_distrib]
  have hne : ∏ j ∈ T, (1 - p j) ≠ 0 :=
    (Finset.prod_pos fun j hj => sub_pos.2 (hp j (hT hj))).ne'
  field_simp

lemma rho_pos (p : Vec n) (i : Fin n) (hp : ∀ j ∈ univ.erase i, p j < 1) : 0 < rho p i :=
  Finset.prod_pos fun j hj => sub_pos.2 (hp j hj)

lemma rho_mul_Pod (p : Vec n) (i : Fin n) (hp : ∀ j ∈ univ.erase i, p j < 1) :
    rho p i * Pod p i = 1 := by
  unfold rho Pod
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun j hj => ?_
  have := sub_pos.2 (hp j hj)
  unfold odds
  field_simp
  ring

lemma contTerm_odds (G : Game n) (p : Vec n) (i : Fin n) (hp : ∀ j ∈ univ.erase i, p j < 1) :
    G.contTerm p i = rho p i * Aodd G p i := by
  unfold Game.contTerm Aodd
  rw [Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun T hT => ?_
  unfold fA
  split_ifs
  · rw [rivalProb_odds p i hp (Finset.mem_powerset.1 hT)]; ring
  · ring

lemma quitPay_odds (G : Game n) (p : Vec n) (i : Fin n) (hp : ∀ j ∈ univ.erase i, p j < 1) :
    G.quitPay p i = rho p i * Qodd G p i := by
  unfold Game.quitPay Qodd
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun T hT => by
    rw [rivalProb_odds p i hp (Finset.mem_powerset.1 hT)]; ring

lemma rivalQ_odds (p : Vec n) (i : Fin n) (hp : ∀ j ∈ univ.erase i, p j < 1) :
    rivalQ p i = rho p i * (Pod p i - 1) := by
  rw [mul_sub, rho_mul_Pod p i hp, mul_one]
  rfl

lemma Aodd_approx (G : Game n) {p : Vec n} (i : Fin n)
    (hm : ∀ j ∈ univ.erase i, 0 ≤ p j) (hp : ∀ j ∈ univ.erase i, p j < 1) :
    |Aodd G p i - ∑ j ∈ univ.erase i, odds p j * G.R i j| ≤
      (G.B - 1) * (Pod p i - 1 - sig p i) := by
  have h := expand1 (odds p) (G.B - 1) (univ.erase i) (fA G i)
    (fun j hj => div_nonneg (hm j hj) (sub_pos.2 (hp j hj)).le) fun T => by
      unfold fA
      split_ifs
      · exact r_bound' G T i
      · simpa using sub_nonneg.2 (B_ge_one' G)
  have e : ∑ j ∈ univ.erase i, odds p j * fA G i {j} = ∑ j ∈ univ.erase i, odds p j * G.R i j :=
    Finset.sum_congr rfl fun j _ => by simp [fA, Game.R]
  rwa [show fA G i ∅ = 0 by simp [fA], sub_zero, e] at h

lemma Qodd_approx (G : Game n) (hG : G.Normalized) {p : Vec n} (i : Fin n)
    (hm : ∀ j ∈ univ.erase i, 0 ≤ p j) (hp : ∀ j ∈ univ.erase i, p j < 1) :
    |Qodd G p i - ∑ j ∈ univ.erase i, odds p j * G.N i j| ≤
      (G.B - 1) * (Pod p i - 1 - sig p i) := by
  have h := expand1 (odds p) (G.B - 1) (univ.erase i) (fun T => G.r (insert i T) i)
    (fun j hj => div_nonneg (hm j hj) (sub_pos.2 (hp j hj)).le) (fun T => r_bound' G _ i)
  beta_reduce at h
  rw [Finset.insert_empty, hG i, sub_zero] at h
  exact h

lemma single_support (G : Game n) (hG : G.Normalized) {k i : Fin n} (hki : k ≠ i) {p : Vec n}
    (hpi0 : 0 ≤ p i) (hpi1 : p i < 1) (hz : ∀ j, j ≠ i → j ≠ k → p j = 0) :
    G.contTerm p k = p i * G.R k i ∧ G.quitPay p k = p i * G.N k i ∧ rivalQ p k = p i := by
  have hiU : i ∈ univ.erase k := Finset.mem_erase.2 ⟨hki.symm, mem_univ i⟩
  have hz' : ∀ j ∈ univ.erase k, j ≠ i → p j = 0 :=
    fun j hj hji => hz j hji (Finset.ne_of_mem_erase hj)
  have hp' : ∀ j ∈ univ.erase k, 0 ≤ p j ∧ p j < 1 := fun j hj => by
    by_cases hji : j = i
    · rw [hji]; exact ⟨hpi0, hpi1⟩
    · rw [hz' j hj hji]; norm_num
  have ho : ∀ j ∈ univ.erase k, j ≠ i → odds p j = 0 := fun j hj hji => by
    simp [odds, hz' j hj hji]
  have hlin : ∀ v : Fin n → ℝ, ∑ j ∈ univ.erase k, odds p j * v j = odds p i * v i := fun v =>
    Finset.sum_eq_single_of_mem i hiU fun j hj hji => by simp [ho j hj hji]
  have hPod : Pod p k = 1 + odds p i :=
    Finset.prod_eq_single_of_mem i hiU fun j hj hji => by simp [ho j hj hji]
  have hsig : sig p k = odds p i := by unfold sig; simpa only [mul_one] using hlin fun _ => 1
  have hrho : rho p k = 1 - p i :=
    Finset.prod_eq_single_of_mem i hiU fun j hj hji => by rw [hz' j hj hji]; ring
  have hp := fun j hj => (hp' j hj).2
  have hA := Aodd_approx G k (fun j hj => (hp' j hj).1) hp
  have hQ := Qodd_approx G hG k (fun j hj => (hp' j hj).1) hp
  rw [hPod, hsig, hlin] at hA hQ
  simp only [add_sub_cancel_left, sub_self, mul_zero, abs_nonpos_iff, sub_eq_zero] at hA hQ
  have hro : rho p k * odds p i = p i := by
    rw [hrho]; unfold odds
    field_simp [(sub_pos.2 hpi1).ne']
  refine ⟨?_, ?_, ?_⟩
  · rw [contTerm_odds G p k hp, hA, ← mul_assoc, hro]
  · rw [quitPay_odds G p k hp, hQ, ← mul_assoc, hro]
  · rw [rivalQ_odds p k hp, hPod, add_sub_cancel_left]; exact hro

lemma exists_ne' (hn : 2 ≤ n) (i : Fin n) : ∃ j, j ≠ i := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
  exact exists_ne i

lemma zero_rivals (G : Game n) (hG : G.Normalized) (hn : 2 ≤ n) {k : Fin n} {p : Vec n}
    (hz : ∀ j, j ≠ k → p j = 0) :
    G.contTerm p k = 0 ∧ G.quitPay p k = 0 ∧ rivalQ p k = 0 := by
  obtain ⟨i, hi⟩ := exists_ne' hn k
  have hpi : p i = 0 := hz i hi
  obtain ⟨h1, h2, h3⟩ := single_support G hG (Ne.symm hi) (p := p) (by rw [hpi])
    (by rw [hpi]; norm_num) (fun j _ hjk => hz j hjk)
  rw [hpi, zero_mul] at h1 h2
  exact ⟨h1, h2, hpi ▸ h3⟩

/-- The set whose infimum is `μ_i`. -/
def muSet (G : Game n) (i : Fin n) : Set ℝ :=
  (fun p => max (G.condPay p i) (G.quitPay p i)) '' {p | IsMixed p ∧ 0 < rivalQ p i}
lemma condPay_bound (G : Game n) {p : Vec n} (hp : IsMixed p) {i : Fin n} (hQ : 0 < rivalQ p i) :
    |G.condPay p i| ≤ G.B - 1 := by
  unfold Game.condPay
  rw [abs_div, abs_of_pos hQ, div_le_iff₀ hQ]
  exact contTerm_bound' G hp i

lemma muSet_lower (G : Game n) (i : Fin n) : ∀ y ∈ muSet G i, -(G.B - 1) ≤ y := by
  rintro _ ⟨p, ⟨hp, hQ⟩, rfl⟩
  exact le_max_of_le_left (abs_le.1 (condPay_bound G hp hQ)).1

lemma muSet_nonempty (G : Game n) (hn : 2 ≤ n) (i : Fin n) : (muSet G i).Nonempty := by
  obtain ⟨j, hj⟩ := exists_ne' hn i
  refine ⟨_, Pi.single j 1, ⟨fun l => by by_cases h : l = j <;> simp [h], ?_⟩, rfl⟩
  unfold rivalQ
  rw [Finset.prod_eq_zero (i := j) (Finset.mem_erase.2 ⟨hj, mem_univ j⟩) (by simp)]
  norm_num

lemma mu_le_of' (G : Game n) (i : Fin n) (p : Vec n) (hp : IsMixed p) (hQ : 0 < rivalQ p i) :
    G.mu i ≤ max (G.condPay p i) (G.quitPay p i) :=
  csInf_le ⟨_, muSet_lower G i⟩ ⟨p, ⟨hp, hQ⟩, rfl⟩
lemma mu_approx' (G : Game n) (hn : 2 ≤ n) (i : Fin n) (η : ℝ) (hη : 0 < η) :
    ∃ p, IsMixed p ∧ 0 < rivalQ p i ∧ max (G.condPay p i) (G.quitPay p i) ≤ G.mu i + η := by
  obtain ⟨_, ⟨p, ⟨hp, hQ⟩, rfl⟩, hlt⟩ :=
    exists_lt_of_csInf_lt (muSet_nonempty G hn i) (lt_add_of_pos_right (G.mu i) hη)
  exact ⟨p, hp, hQ, hlt.le⟩

lemma mu_bounds' (G : Game n) (hn : 2 ≤ n) (i : Fin n) :
    -(G.B - 1) ≤ G.mu i ∧ G.mu i ≤ G.B - 1 := by
  refine ⟨le_csInf (muSet_nonempty G hn i) (muSet_lower G i), ?_⟩
  obtain ⟨_, ⟨p, ⟨hp, hQ⟩, rfl⟩⟩ := muSet_nonempty G hn i
  exact (mu_le_of' G i p hp hQ).trans
    (max_le (abs_le.1 (condPay_bound G hp hQ)).2 (abs_le.1 (quitPay_bound' G hp i)).2)

/-- Lemma 3.1. -/
lemma mu_le_max' (G : Game n) (hG : G.Normalized) {k i : Fin n} (hki : k ≠ i) :
    G.mu k ≤ max (G.R k i) 0 := by
  have key : ∀ τ : ℝ, 0 < τ → τ < 1 → G.mu k ≤ max (G.R k i) (τ * G.N k i) := by
    intro τ h0 h1
    have hpi : (Pi.single i τ : Vec n) i = τ := by simp
    obtain ⟨hA, hb, hQ⟩ := single_support G hG hki (p := Pi.single i τ) (by rw [hpi]; exact h0.le)
      (by rw [hpi]; exact h1) fun j hj _ => by simp [hj]
    rw [hpi] at hA hb hQ
    have hm : IsMixed (Pi.single i τ : Vec n) := fun j => by
      by_cases hj : j = i
      · subst hj; rw [hpi]; exact ⟨h0.le, h1.le⟩
      · simp [hj]
    have := mu_le_of' G k _ hm (by rw [hQ]; exact h0)
    rwa [Game.condPay, hA, hQ, hb, mul_div_cancel_left₀ _ h0.ne'] at this
  have ht : Tendsto (fun τ : ℝ => max (G.R k i) (τ * G.N k i)) (𝓝[>] 0) (𝓝 (max (G.R k i) 0)) := by
    simpa using ((continuous_const.max (continuous_id.mul continuous_const)).tendsto
      (0 : ℝ)).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto ht (by
    filter_upwards [Ioo_mem_nhdsGT one_pos] with τ hτ using key τ hτ.1 hτ.2)

lemma hazard_le_add (p : Vec n) (hm : IsMixed p) (i k : Fin n) (hik : i ≠ k) :
    hazard p ≤ rivalQ p i + rivalQ p k := by
  have hk : k ∈ univ.erase i := Finset.mem_erase.2 ⟨hik.symm, mem_univ k⟩
  have hi : i ∈ univ.erase k := Finset.mem_erase.2 ⟨hik, mem_univ i⟩
  have hP := prod01 hm ((univ.erase i).erase k)
  have e1 : ∏ j ∈ univ.erase i, (1 - p j) = (1 - p k) * ∏ j ∈ (univ.erase i).erase k, (1 - p j) :=
    (Finset.mul_prod_erase _ (fun j => 1 - p j) hk).symm
  have e2 : ∏ j ∈ univ.erase k, (1 - p j) = (1 - p i) * ∏ j ∈ (univ.erase i).erase k, (1 - p j) := by
    rw [← Finset.mul_prod_erase _ (fun j => 1 - p j) hi, Finset.erase_right_comm]
  have e3 : contProb p = (1 - p i) * ((1 - p k) * ∏ j ∈ (univ.erase i).erase k, (1 - p j)) := by
    rw [contProb, ← Finset.mul_prod_erase _ (fun j => 1 - p j) (mem_univ i), e1]
  unfold hazard rivalQ
  rw [e3, e1, e2]
  nlinarith [mul_nonneg (mul_nonneg (hm i).1 (hm k).1) hP.1, hP.2]

lemma hazard_pos' {p : Vec n} (hm : IsMixed p) (hp : p ≠ 0) : 0 < hazard p := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hp
  have hpi : 0 < p i := lt_of_le_of_ne (hm i).1 (Ne.symm hi)
  have hq := rivalQ_mem' hm i
  unfold hazard
  rw [contProb_split' p i]
  nlinarith [mul_le_mul_of_nonneg_left (show 1 - rivalQ p i ≤ 1 by linarith)
    (show 0 ≤ 1 - p i by linarith [(hm i).2])]

lemma quitPay_le_Q (G : Game n) (hG : G.Normalized) {p : Vec n} (hm : IsMixed p) (i : Fin n) :
    |G.quitPay p i| ≤ (G.B - 1) * rivalQ p i := by
  have e : G.quitPay p i = ∑ T ∈ (univ.erase i).powerset.filter (·.Nonempty),
      rivalProb p i T * G.r (insert i T) i := by
    rw [sum_filter_nonempty, Game.quitPay, Finset.insert_empty, hG i, mul_zero, sub_zero]
  rw [e]
  have := abs_wsum_le ((univ.erase i).powerset.filter (·.Nonempty))
    (rivalProb p i) (fun T => G.r (insert i T) i)
    (fun T _ => prodmix hm _ _) (G.B - 1) (fun T _ => r_bound' G _ _)
  rwa [sum_rivalProb_nonempty] at this

/-- Lemma 4.2. -/
lemma hazard_lb' (G : Game n) (hG : G.Normalized) (m : ℝ) (hm0 : 0 < m) (w : Vec n)
    (hw : ∀ i, m ≤ w i) (p : Vec n) (hp : p ∈ G.E w) (hp0 : p ≠ 0) :
    min (1 / 2) (m / (4 * G.B)) ≤ hazard p := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hp0
  have hmix := hp.1
  have hg := (hp.2 i).1 (lt_of_le_of_ne (hmix i).1 (Ne.symm hi))
  unfold Game.gain Game.contPay at hg
  have h1 := abs_le.1 (quitPay_le_Q G hG hmix i)
  have h2 := abs_le.1 (contTerm_bound' G hmix i)
  have hQ := rivalQ_mem' hmix i
  have hQh := rivalQ_le_hazard' hmix i
  have hB := B_ge_one' G
  have hwi := hw i
  have key : (1 - rivalQ p i) * w i ≤ 2 * (G.B - 1) * rivalQ p i := by linarith
  rcases le_or_gt (1 / 2) (rivalQ p i) with hQ2 | hQ2
  · exact (min_le_left _ _).trans (hQ2.trans hQh)
  · apply (min_le_right _ _).trans
    rw [div_le_iff₀ (by positivity)]
    have h3 : m / 2 ≤ (1 - rivalQ p i) * w i := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hQh (by linarith : (0 : ℝ) ≤ 4 * G.B)]

/-- Lemma 3.2: the box is invariant for every lower bound `μ_i - η`, `η ≥ 0`. -/
lemma box_inv' (G : Game n) {η : ℝ} (hη : 0 ≤ η) (w : Vec n) (hw : w ∈ G.K η) (p : Vec n)
    (hp : p ∈ G.E w) : G.Y w p ∈ G.K η := by
  intro i
  have hm := hp.1
  rw [Y_eq_max' G w p hp i]
  have hq := rivalQ_mem' hm i
  have hB := B_ge_one' G
  have hb := abs_le.1 (quitPay_bound' G hm i)
  have hA := abs_le.1 (contTerm_bound' G hm i)
  obtain ⟨hlo, hhi⟩ := hw i
  unfold Game.contPay
  constructor
  · rcases hq.1.lt_or_eq with hQ | hQ
    · have hmu := mu_le_of' G i p hm hQ
      rcases lt_or_ge (G.quitPay p i) (G.mu i) with h | h
      · apply le_max_of_le_right
        have hc : G.mu i ≤ G.condPay p i := by
          by_contra hc
          linarith [max_lt (not_le.1 hc) h]
        have he : G.contTerm p i = rivalQ p i * G.condPay p i := by
          unfold Game.condPay; field_simp
        rw [he]
        nlinarith [mul_le_mul_of_nonneg_left hc hQ.le,
          mul_le_mul_of_nonneg_left hlo (by linarith : (0 : ℝ) ≤ 1 - rivalQ p i),
          mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - rivalQ p i) hη]
      · exact le_max_of_le_left (by linarith)
    · apply le_max_of_le_right
      rw [← hQ] at hA ⊢
      rw [show G.contTerm p i = 0 by linarith [hA.1, hA.2]]
      linarith
  · apply max_le (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left hhi (by linarith : (0 : ℝ) ≤ 1 - rivalQ p i)]

lemma zero_mem_E' (G : Game n) (hG : G.Normalized) (hn : 2 ≤ n) (w : Vec n) :
    (0 : Vec n) ∈ G.E w ↔ ∀ i, 0 ≤ w i := by
  have hg : ∀ i, G.gain w 0 i = -w i := fun i => by
    obtain ⟨h1, h2, h3⟩ := zero_rivals G hG hn (k := i) (p := (0 : Vec n)) (fun j _ => rfl)
    unfold Game.gain Game.contPay
    rw [h1, h2, h3]; ring
  constructor
  · rintro ⟨_, h⟩ i
    have := (h i).2 (by simp)
    rw [hg] at this
    linarith
  · intro h
    refine ⟨fun j => by simp, fun i => ⟨fun h0 => by simp at h0, fun _ => ?_⟩⟩
    rw [hg]; linarith [h i]

lemma Y_zero' (G : Game n) (hG : G.Normalized) (hn : 2 ≤ n) (w : Vec n) : G.Y w 0 = w := by
  funext i
  obtain ⟨h1, h2, h3⟩ := zero_rivals G hG hn (k := i) (p := (0 : Vec n)) (fun j _ => rfl)
  rw [Y_decomp', Game.contPay, h1, h3]
  simp

lemma solo' (G : Game n) (hG : G.Normalized) (hn : 2 ≤ n) (w : Vec n) (i : Fin n)
    (hwi : w i = 0) (hpos : ∀ k, k ≠ i → 0 < w k) :
    ∃ τ₀ > 0, ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ →
      Pi.single i τ ∈ G.E w ∧ hazard (Pi.single i τ : Vec n) = τ ∧
        G.Y w (Pi.single i τ) = w + τ • (G.Rcol i - w) := by
  obtain ⟨j, hj⟩ := exists_ne' hn i
  obtain ⟨k₀, hk₀, hmin⟩ := Finset.exists_min_image (univ.erase i) w
    ⟨j, Finset.mem_erase.2 ⟨hj, mem_univ j⟩⟩
  have hm : 0 < w k₀ := hpos k₀ (Finset.ne_of_mem_erase hk₀)
  have hB := B_ge_one' G
  refine ⟨min (1 / 2) (w k₀ / (4 * G.B)), lt_min (by norm_num) (by positivity), ?_⟩
  intro τ hτ hτ0
  have hτ1 : τ ≤ 1 / 2 := hτ0.trans (min_le_left _ _)
  have hτm : τ * (4 * G.B) ≤ w k₀ := by
    rw [← le_div_iff₀ (by positivity)]; exact hτ0.trans (min_le_right _ _)
  set p : Vec n := Pi.single i τ with hp_def
  have hpi : p i = τ := by simp [p]
  have hpk : ∀ k, k ≠ i → p k = 0 := fun k hk => by simp [p, hk]
  have hzi := zero_rivals G hG hn (k := i) (p := p) hpk
  have hsk : ∀ k, k ≠ i →
      G.contTerm p k = τ * G.R k i ∧ G.quitPay p k = τ * G.N k i ∧ rivalQ p k = τ := by
    intro k hk
    have := single_support G hG hk (p := p) (by rw [hpi]; exact hτ.le) (by rw [hpi]; linarith)
      (fun j hj _ => hpk j hj)
    rwa [hpi] at this
  have hgi : G.gain w p i = 0 := by
    obtain ⟨h1, h2, h3⟩ := hzi
    rw [Game.gain, Game.contPay, h1, h2, h3, hwi]; ring
  have hgk : ∀ k, k ≠ i → G.gain w p k ≤ 0 := by
    intro k hk
    obtain ⟨h1, h2, h3⟩ := hsk k hk
    rw [Game.gain, Game.contPay, h1, h2, h3]
    have hN := abs_le.1 (r_bound' G {k, i} k)
    have hR := abs_le.1 (r_bound' G {i} k)
    have hwk : w k₀ ≤ w k := hmin k (Finset.mem_erase.2 ⟨hk, mem_univ k⟩)
    have e2 := mul_le_mul_of_nonneg_left (show G.N k i - G.R k i ≤ 2 * (G.B - 1) by
      unfold Game.N Game.R; linarith) hτ.le
    nlinarith
  refine ⟨⟨fun l => ?_, fun k => ?_⟩, ?_, ?_⟩
  · by_cases hl : l = i
    · rw [hl, hpi]; exact ⟨hτ.le, by linarith⟩
    · rw [hpk l hl]; norm_num
  · by_cases hk : k = i
    · rw [hk, hgi]; exact ⟨fun _ => le_rfl, fun _ => le_rfl⟩
    · rw [hpk k hk]
      exact ⟨fun h => absurd h (lt_irrefl 0), fun _ => hgk k hk⟩
  · simp [hazard, contProb, p, Pi.single_apply, sub_ite]
  · funext k
    rw [Y_decomp']
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Game.Rcol, Game.contPay]
    by_cases hk : k = i
    · obtain ⟨h1, h2, h3⟩ := hzi
      rw [hk, h1, h2, h3, hpi, hwi, hG i]; ring
    · obtain ⟨h1, h2, h3⟩ := hsk k hk
      rw [h1, h2, h3, hpk k hk, Game.R]; ring

lemma Y_continuous' (G : Game n) : Continuous (fun q : Vec n × Vec n => G.Y q.1 q.2) := by
  refine continuous_pi fun i => ?_
  simp only [Game.Y, Game.stagePay, probSet, contProb]
  fun_prop

lemma gain_continuous' (G : Game n) (i : Fin n) :
    Continuous (fun q : Vec n × Vec n => G.gain q.1 q.2 i) := by
  simp only [Game.gain, Game.contPay, Game.quitPay, Game.contTerm, rivalProb, rivalQ]
  fun_prop

lemma E_graph_closed' (G : Game n) : IsClosed {q : Vec n × Vec n | q.2 ∈ G.E q.1} := by
  have hc : ∀ i, Continuous (fun q : Vec n × Vec n => q.2 i) :=
    fun i => (continuous_apply i).comp continuous_snd
  have : {q : Vec n × Vec n | q.2 ∈ G.E q.1} = ⋂ i, ({q | 0 ≤ q.2 i} ∩ {q | q.2 i ≤ 1}) ∩
      ({q | 0 < q.2 i → 0 ≤ G.gain q.1 q.2 i} ∩ {q | q.2 i < 1 → G.gain q.1 q.2 i ≤ 0}) :=
    Set.ext fun q => ⟨fun ⟨hm, h⟩ => Set.mem_iInter.2 fun i => ⟨hm i, h i⟩,
      fun h => ⟨fun i => (Set.mem_iInter.1 h i).1, fun i => (Set.mem_iInter.1 h i).2⟩⟩
  rw [this]
  refine isClosed_iInter fun i => ((isClosed_le continuous_const (hc i)).inter
    (isClosed_le (hc i) continuous_const)).inter ((isClosed_imp ?_ ?_).inter (isClosed_imp ?_ ?_))
  · exact isOpen_lt continuous_const (hc i)
  · exact isClosed_le continuous_const (gain_continuous' G i)
  · exact isOpen_lt (hc i) continuous_const
  · exact isClosed_le (gain_continuous' G i) continuous_const

end OneShotAux

open OneShotAux in
theorem Game.oneShotFacts (G : Game n) (hG : G.Normalized) (hn : 2 ≤ n) : G.OneShotFacts where
  norm := hG
  B_ge_one := B_ge_one' G
  r_bound := r_bound' G
  c_bound := c_bound' G
  Y_decomp := Y_decomp' G
  quitPay_update := quitPay_update G
  contTerm_update := contTerm_update G
  rivalQ_update := rivalQ_update
  contProb_split := contProb_split'
  probSet_sum := probSet_sum_nonempty
  Y_eq_max w p hp i := Y_eq_max' G w p hp i
  E_mixed _ _ hp := hp.1
  quitPay_bound _ hp i := quitPay_bound' G hp i
  contTerm_bound _ hp i := contTerm_bound' G hp i
  stagePay_bound _ hp i := stagePay_bound' G hp i
  rivalQ_mem _ hp i := rivalQ_mem' hp i
  hazard_mem _ hp := hazard_mem' hp
  rivalQ_le_hazard _ hp i := rivalQ_le_hazard' hp i
  hazard_le_rivalQ_add p hp i k hik := hazard_le_add p hp i k hik
  mu_bounds := mu_bounds' G hn
  mu_le_of := mu_le_of' G
  mu_approx := mu_approx' G hn
  mu_le_max _ _ hki := mu_le_max' G hG hki
  box_inv _ hη := box_inv' G hη
  zero_mem_E := zero_mem_E' G hG hn
  Y_zero := Y_zero' G hG hn
  hazard_zero := by simp [hazard, contProb]
  hazard_pos _ hp h0 := hazard_pos' hp h0
  hazard_lb := hazard_lb' G hG
  solo := solo' G hG hn
  E_graph_closed := E_graph_closed' G
  Y_continuous := Y_continuous' G
  gain_continuous := gain_continuous' G

end QG
