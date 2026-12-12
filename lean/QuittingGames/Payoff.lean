import QuittingGames.Interfaces

/-!
# Payoffs of the dynamic game, chains to ε-equilibria, and Cases (ii)–(iii)
Paper: Section 2 (payoffs), Lemmas 3.5, 3.6, Corollary 3.7, Theorem 5.5 (ii)–(iii).
-/

open Finset

noncomputable section

namespace QG

namespace PayoffAux

variable {n : ℕ}

theorem contProb_nonneg {p : Vec n} (hp : IsMixed p) : 0 ≤ contProb p :=
  prod_nonneg fun j _ => by linarith [(hp j).2]

theorem contProb_le_one {p : Vec n} (hp : IsMixed p) : contProb p ≤ 1 :=
  prod_le_one₀ (fun j _ => by linarith [(hp j).2]) fun j _ => by linarith [(hp j).1]

theorem survive_zero (x : Profile n) : survive x 0 = 1 := by simp [survive]

theorem survive_succ (x : Profile n) (t : ℕ) :
    survive x (t + 1) = survive x t * contProb (x t) := by
  simp [survive, prod_range_succ]

theorem survive_nonneg {x : Profile n} (hx : IsProfile x) (t : ℕ) : 0 ≤ survive x t :=
  prod_nonneg fun s _ => contProb_nonneg (hx s)

theorem survive_anti {x : Profile n} (hx : IsProfile x) : Antitone (survive x) :=
  antitone_nat_of_succ_le fun t => by
    rw [survive_succ]; exact mul_le_of_le_one_right (survive_nonneg hx t) (contProb_le_one (hx t))

theorem survive_bdd (x : Profile n) (hx : IsProfile x) : BddBelow (Set.range (survive x)) :=
  ⟨0, by rintro _ ⟨t, rfl⟩; exact survive_nonneg hx t⟩

theorem iInf_survive_nonneg {x : Profile n} (hx : IsProfile x) : 0 ≤ ⨅ t, survive x t :=
  le_ciInf (survive_nonneg hx)

theorem iInf_survive_le_one {x : Profile n} (hx : IsProfile x) : (⨅ t, survive x t) ≤ 1 :=
  (ciInf_le (survive_bdd x hx) 0).trans (by rw [survive_zero])

theorem hasSum_survive_hazard {x : Profile n} (hx : IsProfile x) :
    HasSum (fun t => survive x t * hazard (x t)) (1 - ⨅ t, survive x t) := by
  have h1 : ∀ t, survive x t * hazard (x t) = survive x t - survive x (t + 1) := fun t => by
    rw [survive_succ, hazard]; ring
  have hps : ∀ N, ∑ t ∈ range N, survive x t * hazard (x t) = 1 - survive x N := fun N => by
    simp_rw [h1]; rw [sum_range_sub', survive_zero]
  rw [hasSum_iff_tendsto_nat_of_nonneg fun t => mul_nonneg (survive_nonneg hx t)
    (by unfold hazard; linarith [contProb_le_one (hx t)])]
  simp_rw [hps]
  exact (tendsto_atTop_ciInf (survive_anti hx) (survive_bdd x hx)).const_sub 1

theorem probSet_sum' (p : Vec n) :
    ∑ S ∈ univ.filter (fun S : Finset (Fin n) => S.Nonempty), probSet p S = hazard p := by
  classical
  have h := prod_add (fun j => p j) (fun j => 1 - p j) (univ : Finset (Fin n))
  simp only [add_sub_cancel, prod_const_one, powerset_univ] at h
  have hall : ∑ S : Finset (Fin n), probSet p S = 1 := by rw [h]; rfl
  have h2 : (univ.filter fun S : Finset (Fin n) => S.Nonempty) = univ.erase ∅ := by
    ext S; simp [← ne_empty_iff_nonempty]
  have h3 : probSet p ∅ = contProb p := by simp [probSet, contProb]
  rw [h2, hazard, ← hall, ← add_sum_erase _ _ (mem_univ ∅), h3]
  ring

theorem abs_r_le_B (G : Game n) (S : Finset (Fin n)) (i : Fin n) : |G.r S i| ≤ G.B := by
  have h1 : |G.r S i| ≤ ∑ k, |G.r S k| :=
    single_le_sum (f := fun k => |G.r S k|) (fun k _ => abs_nonneg _) (mem_univ i)
  have h2 : ∑ k, |G.r S k| ≤ ∑ S' : Finset (Fin n), ∑ k, |G.r S' k| :=
    single_le_sum (f := fun S' => ∑ k, |G.r S' k|)
      (fun S' _ => sum_nonneg fun k _ => abs_nonneg _) (mem_univ S)
  have h3 : 0 ≤ ∑ k, |G.c k| := sum_nonneg fun k _ => abs_nonneg _
  unfold Game.B; linarith

theorem summable_payoff (G : Game n) {x : Profile n} (hx : IsProfile x) (i : Fin n) :
    Summable (fun t => survive x t * G.stagePay (x t) i) := by
  refine Summable.of_norm_bounded ((hasSum_survive_hazard hx).summable.mul_left G.B) fun t => ?_
  have hp := hx t
  have h : |G.stagePay (x t) i| ≤ G.B * hazard (x t) := by
    unfold Game.stagePay
    rw [← probSet_sum' (x t), mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun S _ => ?_)
    have h0 : 0 ≤ probSet (x t) S :=
      mul_nonneg (prod_nonneg fun j _ => (hp j).1) (prod_nonneg fun j _ => by linarith [(hp j).2])
    rw [abs_mul, abs_of_nonneg h0]
    nlinarith [abs_r_le_B G S i]
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (survive_nonneg hx t)]
  nlinarith [survive_nonneg hx t]

theorem isProfile_deviate {x : Profile n} (hx : IsProfile x) (i : Fin n) {y : ℕ → ℝ}
    (hy : ∀ t, 0 ≤ y t ∧ y t ≤ 1) : IsProfile (deviate x i y) := by
  intro t j
  by_cases h : j = i
  · subst h; simp [deviate, hy t]
  · simp only [deviate, Function.update_of_ne h]; exact hx t j

end PayoffAux

open PayoffAux

/-- Normalization shifts every payoff of player `i` by `-r_i({i})`. -/
theorem Game.payoff_normalize (G : Game n) (x : Profile n) (hx : IsProfile x) (i : Fin n) :
    G.normalize.payoff x i = G.payoff x i - G.r {i} i := by
  have h2 := (hasSum_survive_hazard hx).summable
  have h3 : ∑' t, survive x t * G.normalize.stagePay (x t) i =
      (∑' t, survive x t * G.stagePay (x t) i) - G.r {i} i * ∑' t, survive x t * hazard (x t) := by
    have : ∀ t, survive x t * G.normalize.stagePay (x t) i = survive x t * G.stagePay (x t) i -
        G.r {i} i * (survive x t * hazard (x t)) := fun t => by
      simp only [Game.stagePay, Game.normalize, mul_sub, sum_sub_distrib, ← sum_mul, probSet_sum']
      ring
    simp_rw [this]
    rw [Summable.tsum_sub (summable_payoff G hx i) (h2.mul_left _), tsum_mul_left]
  rw [Game.payoff, Game.payoff, h3, (hasSum_survive_hazard hx).tsum_eq]
  simp only [Game.normalize]
  ring

theorem Game.isEpsEq_normalize_iff (G : Game n) (x : Profile n) (ε : ℝ) :
    G.normalize.IsEpsEq x ε ↔ G.IsEpsEq x ε := by
  refine and_congr_right fun hx => forall₂_congr fun i y => imp_congr_right fun hy => ?_
  rw [G.payoff_normalize _ (isProfile_deviate hx i hy), G.payoff_normalize _ hx]
  constructor <;> intro h <;> linarith

namespace PayoffAux

theorem stagePay_eq (G : Game n) (hO : G.OneShotFacts) (p : Vec n) (i : Fin n) :
    G.stagePay p i = p i * G.quitPay p i + (1 - p i) * G.contTerm p i := by
  simpa [Game.Y, Game.contPay] using hO.Y_decomp 0 p i

theorem stagePay_update (G : Game n) (hO : G.OneShotFacts) (p : Vec n) (i : Fin n) (y : ℝ) :
    G.stagePay (Function.update p i y) i = y * G.quitPay p i + (1 - y) * G.contTerm p i := by
  rw [stagePay_eq G hO, hO.quitPay_update, hO.contTerm_update, Function.update_self]

theorem contProb_update (G : Game n) (hO : G.OneShotFacts) (p : Vec n) (i : Fin n) (y : ℝ) :
    contProb (Function.update p i y) = (1 - y) * (1 - rivalQ p i) := by
  rw [hO.contProb_split _ i, hO.rivalQ_update, Function.update_self]

theorem iInf_survive_eq_zero {x : Profile n} (hx : IsProfile x) {τ : ℝ} (hτ : 0 < τ)
    (h : ∀ t, contProb (x t) ≤ 1 - τ) : (⨅ t, survive x t) = 0 := by
  have hle : ∀ t, survive x t ≤ (1 - τ) ^ t := fun t => by
    induction t with
    | zero => simp [survive_zero]
    | succ t ih =>
      rw [survive_succ, pow_succ]
      exact mul_le_mul ih (h t) (contProb_nonneg (hx t)) ((survive_nonneg hx t).trans ih)
  have h1 : 0 ≤ 1 - τ := (contProb_nonneg (hx 0)).trans (h 0)
  exact le_antisymm (ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one h1 (by linarith))
    fun t => (ciInf_le (survive_bdd x hx) t).trans (hle t)) (iInf_survive_nonneg hx)

theorem hasSum_survive_mul_hazard {x : Profile n} (hx : IsProfile x) (K : ℝ)
    (h0 : (⨅ t, survive x t) = 0) : HasSum (fun t => survive x t * (hazard (x t) * K)) K := by
  have hs := (hasSum_survive_hazard hx).mul_right K
  rw [h0, sub_zero, one_mul] at hs
  simpa [mul_assoc] using hs

theorem payoff_le_of_stage (G : Game n) {x : Profile n} (hx : IsProfile x) (i : Fin n) (K : ℝ)
    (h : ∀ t, G.stagePay (x t) i ≤ hazard (x t) * K) (h0 : (⨅ t, survive x t) = 0) :
    G.payoff x i ≤ K := by
  have := hasSum_le (fun t => mul_le_mul_of_nonneg_left (h t) (survive_nonneg hx t))
    (summable_payoff G hx i).hasSum (hasSum_survive_mul_hazard hx K h0)
  rw [Game.payoff, h0]; simpa using this

theorem payoff_eq_of_stage (G : Game n) {x : Profile n} (hx : IsProfile x) (i : Fin n) (K : ℝ)
    (h : ∀ t, G.stagePay (x t) i = hazard (x t) * K) (h0 : (⨅ t, survive x t) = 0) :
    G.payoff x i = K := by
  have := hasSum_survive_mul_hazard hx K h0
  simp_rw [← h] at this
  rw [Game.payoff, h0, this.tsum_eq]; ring

end PayoffAux

/-- Theorem 5.5(iii). -/
theorem Game.caseIII (G : Game n) (hO : G.OneShotFacts) (hc : ∀ i, 0 ≤ G.c i) :
    G.IsEpsEq (fun _ _ => 0) 0 := by
  have hx : IsProfile (fun _ _ => (0 : ℝ) : Profile n) := fun t j => by simp
  refine ⟨hx, fun i y hy => ?_⟩
  have hx' := isProfile_deviate hx i hy
  have hsv : ∀ t, survive (fun _ _ => (0 : ℝ) : Profile n) t = 1 := fun t => by
    simp [survive, contProb]
  have h0 : G.stagePay (fun _ : Fin n => (0 : ℝ)) i = 0 := by
    have h : G.stagePay (0 : Vec n) i = 0 := by simpa [Game.Y] using congrFun (hO.Y_zero 0) i
    exact h
  have hct : G.contTerm (0 : Vec n) i = 0 := by
    simpa [rivalQ] using hO.contTerm_bound 0 (fun j => by simp) i
  have hpay : G.payoff (fun _ _ => 0) i = G.c i := by
    simp only [Game.payoff, hsv, one_mul, h0, tsum_zero, ciInf_const, zero_add]
  have hq : G.quitPay (0 : Vec n) i ≤ 0 := by
    have := (((hO.zero_mem_E 0).2 fun j => le_refl _ : (0 : Vec n) ∈ G.E 0).2 i).2 (by simp)
    simp only [Game.gain, Game.contPay, hct, Pi.zero_apply, mul_zero, add_zero] at this
    linarith
  have hst : ∀ t, G.stagePay (deviate (fun _ _ => (0 : ℝ)) i y t) i ≤ 0 := fun t => by
    show G.stagePay (Function.update (0 : Vec n) i (y t)) i ≤ 0
    rw [stagePay_update G hO, hct]
    nlinarith [(hy t).1]
  rw [hpay, add_zero, Game.payoff]
  have h1 : ∑' t, survive (deviate (fun _ _ => (0 : ℝ)) i y) t *
      G.stagePay (deviate (fun _ _ => (0 : ℝ)) i y t) i ≤ 0 :=
    tsum_nonpos fun t => mul_nonpos_of_nonneg_of_nonpos (survive_nonneg hx' t) (hst t)
  nlinarith [iInf_survive_le_one hx', iInf_survive_nonneg hx', hc i]

/-- Theorem 5.5(ii). -/
theorem Game.caseII (G : Game n) (hO : G.OneShotFacts) (_hn : 2 ≤ n) (hpos : ∀ i, 0 < G.mu i)
    (i₀ : Fin n) (hc : G.c i₀ ≤ 0) : ∃ x : Profile n, G.IsEpsEq x 0 := by
  classical
  clear _hn
  have hR : ∀ k, k ≠ i₀ → 0 < G.R k i₀ := fun k hk => by
    by_contra h3
    have := hO.mu_le_max k i₀ hk
    rw [max_eq_right (not_lt.1 h3)] at this
    linarith [hpos k]
  set w : Vec n := fun k => if k = i₀ then 0 else G.R k i₀ with hw
  have hw0 : w i₀ = 0 := by simp [hw]
  have hwk : ∀ k, k ≠ i₀ → w k = G.R k i₀ := fun k hk => by simp [hw, hk]
  obtain ⟨τ, hτ, hsolo⟩ := hO.solo w i₀ hw0 (fun k hk => by rw [hwk k hk]; exact hR k hk)
  obtain ⟨hE, hhaz, hY⟩ := hsolo τ hτ le_rfl
  set p : Vec n := Pi.single i₀ τ with hp
  have hpm : IsMixed p := hO.E_mixed w p hE
  have hpi₀ : p i₀ = τ := by simp [hp]
  have hpk : ∀ k, k ≠ i₀ → p k = 0 := fun k hk => by simp [hp, hk]
  have hcp : contProb p = 1 - τ := by rw [← hhaz, hazard]; ring
  have hx : IsProfile (fun _ => p : Profile n) := fun _ => hpm
  refine ⟨fun _ => p, hx, fun i y hy => ?_⟩
  have hx' := isProfile_deviate hx i hy
  have hdev : ∀ t, deviate (fun _ => p) i y t = Function.update p i (y t) := fun t => rfl
  have hinf : (⨅ t, survive (fun _ => p : Profile n) t) = 0 :=
    iInf_survive_eq_zero hx hτ fun t => hcp.le
  have hYk : ∀ k, G.stagePay p k + (1 - τ) * w k = w k + τ * (G.R k i₀ - w k) := fun k => by
    have h1 : G.Y w p k = G.stagePay p k + (1 - τ) * w k := by simp only [Game.Y, hcp]
    have h2 : G.Y w p k = w k + τ * (G.R k i₀ - w k) := by rw [hY]; simp [Game.Rcol, Game.R]
    rw [← h1, h2]
  rw [add_zero]
  by_cases hi : i = i₀
  · subst hi
    have hsp : G.stagePay p i = 0 := by
      have h2 := hYk i
      rw [hw0, show G.R i i = 0 from hO.norm i] at h2; linarith
    have hrq : rivalQ p i = 0 := by
      rw [rivalQ, prod_eq_one fun j hj => by rw [hpk j (ne_of_mem_erase hj)]; ring]; ring
    have hct : G.contTerm p i = 0 := by
      simpa [hrq] using hO.contTerm_bound p hpm i
    have hqp : G.quitPay p i = 0 := by
      have := stagePay_eq G hO p i
      rw [hsp, hct, hpi₀, mul_zero, add_zero] at this
      exact (mul_eq_zero.1 this.symm).resolve_left hτ.ne'
    have hst : ∀ t, G.stagePay (deviate (fun _ => p) i y t) i = 0 := fun t => by
      rw [hdev, stagePay_update G hO, hqp, hct]; ring
    rw [payoff_eq_of_stage G hx i 0 (fun t => by simp [hsp]) hinf, Game.payoff]
    simp only [hst, mul_zero, tsum_zero, zero_add]
    exact mul_nonpos_of_nonneg_of_nonpos (iInf_survive_nonneg hx') hc
  · have hsp : G.stagePay p i = τ * G.R i i₀ := by
      have h2 := hYk i
      rw [hwk i hi] at h2; linarith
    have hct : G.contTerm p i = τ * G.R i i₀ := by
      have := stagePay_eq G hO p i
      rw [hpk i hi, hsp] at this; linarith
    have hrq : rivalQ p i = τ := by
      have := hO.contProb_split p i
      rw [hcp, hpk i hi] at this; linarith
    have hqp : G.quitPay p i ≤ G.R i i₀ := by
      have := (hE.2 i).2 (by rw [hpk i hi]; norm_num)
      simp only [Game.gain, Game.contPay, hct, hrq, hwk i hi] at this
      nlinarith
    rw [payoff_eq_of_stage G hx i (G.R i i₀) (fun t => by rw [hsp, hhaz]) hinf]
    have hcp' : ∀ t, contProb (deviate (fun _ => p) i y t) = (1 - y t) * (1 - τ) := fun t => by
      rw [hdev, contProb_update G hO, hrq]
    refine payoff_le_of_stage G hx' i _ (fun t => ?_) ?_
    · rw [hdev, stagePay_update G hO, hct, hazard, ← hdev, hcp']
      nlinarith [mul_le_mul_of_nonneg_left hqp (hy t).1]
    · refine iInf_survive_eq_zero hx' hτ fun t => ?_
      rw [hcp']
      nlinarith [(hy t).1, hO.E_mixed w p hE i₀]

namespace PayoffAux

/-- Honest value of the stages `s, …, s+K-1` (conditional on reaching `s`). -/
def hv (G : Game n) (x : Profile n) : ℕ → ℕ → Vec n
  | 0, _ => 0
  | K + 1, s => G.Y (hv G x K (s + 1)) (x s)

/-- Best-reply value of player `i` on the stages `s, …, s+K-1` against `x_{-i}`. -/
def dv (G : Game n) (x : Profile n) (i : Fin n) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | K + 1, s => max (G.quitPay (x s) i)
      (G.contTerm (x s) i + (1 - rivalQ (x s) i) * dv G x i K (s + 1))

theorem sum_hv (G : Game n) (x : Profile n) (i : Fin n) (K : ℕ) :
    ∀ s, ∑ t ∈ range K, survive x (s + t) * G.stagePay (x (s + t)) i =
      survive x s * hv G x K s i := by
  induction K with
  | zero => intro s; simp [hv]
  | succ K ih =>
    intro s
    rw [sum_range_succ']
    have h1 : ∑ t ∈ range K, survive x (s + (t + 1)) * G.stagePay (x (s + (t + 1))) i =
        ∑ t ∈ range K, survive x ((s + 1) + t) * G.stagePay (x ((s + 1) + t)) i :=
      sum_congr rfl fun t _ => by rw [show s + (t + 1) = (s + 1) + t by ring]
    rw [h1, ih (s + 1), add_zero, survive_succ, hv]
    simp only [Game.Y]
    ring

theorem payoff_eq_hv (G : Game n) {x : Profile n} (hx : IsProfile x) (i : Fin n) (N : ℕ)
    (hN : contProb (x N) = 0) : G.payoff x i = hv G x (N + 1) 0 i := by
  have hz : ∀ t, N + 1 ≤ t → survive x t = 0 := fun t ht =>
    prod_eq_zero (mem_range.2 (by omega)) hN
  have hinf : (⨅ t, survive x t) = 0 :=
    le_antisymm ((ciInf_le (survive_bdd x hx) (N + 1)).trans (hz _ le_rfl).le)
      (iInf_survive_nonneg hx)
  have hts : ∑' t, survive x t * G.stagePay (x t) i =
      ∑ t ∈ range (N + 1), survive x t * G.stagePay (x t) i :=
    tsum_eq_sum fun t ht => by rw [hz t (by simpa using ht), zero_mul]
  have := sum_hv G x i (N + 1) 0
  simp only [zero_add, survive_zero, one_mul] at this
  rw [Game.payoff, hinf, hts, this]; ring

theorem hv_dev_le (G : Game n) (hO : G.OneShotFacts) {x : Profile n} (hx : IsProfile x)
    (i : Fin n) {y : ℕ → ℝ} (hy : ∀ t, 0 ≤ y t ∧ y t ≤ 1) (K : ℕ) :
    ∀ s, hv G (deviate x i y) K s i ≤ dv G x i K s := by
  induction K with
  | zero => intro s; simp [hv, dv]
  | succ K ih =>
    intro s
    rw [hv, dv]
    simp only [Game.Y]
    rw [show deviate x i y s = Function.update (x s) i (y s) from rfl, stagePay_update G hO,
      contProb_update G hO]
    have h1 := mul_le_mul_of_nonneg_left (ih (s + 1))
      (by linarith [(hO.rivalQ_mem (x s) (hx s) i).2] : (0 : ℝ) ≤ 1 - rivalQ (x s) i)
    have h2 := le_max_left (G.quitPay (x s) i) (G.contTerm (x s) i +
      (1 - rivalQ (x s) i) * dv G x i K (s + 1))
    have h3 := le_max_right (G.quitPay (x s) i) (G.contTerm (x s) i +
      (1 - rivalQ (x s) i) * dv G x i K (s + 1))
    nlinarith [(hy s).1, (hy s).2]

theorem abs_hv_le (G : Game n) (hO : G.OneShotFacts) {x : Profile n} (hx : IsProfile x)
    (i : Fin n) (K : ℕ) : ∀ s, |hv G x K s i| ≤ G.B - 1 := by
  induction K with
  | zero => intro s; simp [hv]; linarith [hO.B_ge_one]
  | succ K ih =>
    intro s
    rw [hv]
    simp only [Game.Y]
    obtain ⟨h1, h1'⟩ := abs_le.1 (hO.stagePay_bound (x s) (hx s) i)
    obtain ⟨h2, h2'⟩ := abs_le.1 (ih (s + 1))
    have hc0 := contProb_nonneg (hx s)
    rw [hazard] at h1 h1'
    rw [abs_le]; constructor <;> nlinarith [mul_le_mul_of_nonneg_left h2 hc0,
      mul_le_mul_of_nonneg_left h2' hc0]

theorem dv_le (G : Game n) (hO : G.OneShotFacts) {x : Profile n} (hx : IsProfile x)
    (i : Fin n) (K : ℕ) : ∀ s, dv G x i K s ≤ G.B - 1 := by
  induction K with
  | zero => intro s; simp [dv]; linarith [hO.B_ge_one]
  | succ K ih =>
    intro s
    rw [dv]
    have h1 := (abs_le.1 (hO.quitPay_bound (x s) (hx s) i)).2
    have h2 := (abs_le.1 (hO.contTerm_bound (x s) (hx s) i)).2
    have hq0 : (0 : ℝ) ≤ 1 - rivalQ (x s) i := by linarith [(hO.rivalQ_mem (x s) (hx s) i).2]
    exact max_le h1 (by nlinarith [mul_le_mul_of_nonneg_left (ih (s + 1)) hq0])

theorem honest_step {s Δ z r Y : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hz : |z| ≤ r)
    (hΔ : |Δ| ≤ r + Y) : |s * Δ - (1 - s) * z| ≤ r + s * Y := by
  have h1 := abs_le.1 hz
  have h2 := abs_le.1 hΔ
  have hs' : 0 ≤ 1 - s := by linarith
  rw [abs_le]; constructor <;> nlinarith [mul_le_mul_of_nonneg_left h2.1 hs0,
    mul_le_mul_of_nonneg_left h2.2 hs0, mul_le_mul_of_nonneg_left h1.1 hs',
    mul_le_mul_of_nonneg_left h1.2 hs']

theorem best_step {b A Q D w z r Y : ℝ} (hQ0 : 0 ≤ Q) (hQ1 : Q ≤ 1) (hz : |z| ≤ r)
    (hY0 : 0 ≤ Y) (hΔ : D - (w + z) ≤ r + Y) :
    max b (A + (1 - Q) * D) - (max b (A + (1 - Q) * w) + z) ≤ r + (1 - Q) * Y := by
  have hz' := abs_le.mp hz
  have h1 := le_max_left b (A + (1 - Q) * w)
  have h2 := le_max_right b (A + (1 - Q) * w)
  have h3 : 0 ≤ (1 - Q) * Y := mul_nonneg (by linarith) hY0
  rcases le_total b (A + (1 - Q) * D) with h | h
  · rw [max_eq_right h]
    have := mul_le_mul_of_nonneg_left hΔ (by linarith : (0 : ℝ) ≤ 1 - Q)
    nlinarith
  · rw [max_eq_left h]; linarith

/-- Common induction: `f j ≤ r + c_j Y` whenever `g j ≤ r + Y`, and `g j ≤ f (j-1) + e j`. -/
theorem rec_aux (m : ℕ) (f g e c : ℕ → ℝ) (r X : ℝ) (hc : ∀ j < m, 0 ≤ c j ∧ c j ≤ 1)
    (he0 : ∀ j, 0 ≤ e j) (hX0 : 0 ≤ X) (hr : 0 ≤ r)
    (hstep : ∀ j < m, ∀ Y, 0 ≤ Y → g j ≤ r + Y → f j ≤ r + c j * Y)
    (hg0 : g 0 ≤ X) (hg : ∀ j, 1 ≤ j → j < m → g j ≤ f (j - 1) + e j) :
    ∀ j < m, f j ≤ r + ∑ k ∈ Ico 1 (j + 1), e k + (∏ k ∈ range (j + 1), c k) * X := by
  intro j
  induction j with
  | zero => intro h0; simpa using hstep 0 h0 X hX0 (by linarith)
  | succ j ih =>
    intro hj
    have ih' := ih (by omega)
    have hej := hg (j + 1) (by omega) hj
    simp only [Nat.add_sub_cancel] at hej
    set E := ∑ k ∈ Ico 1 (j + 1), e k
    set P := ∏ k ∈ range (j + 1), c k
    have hE0 : 0 ≤ E := sum_nonneg fun k _ => he0 k
    have hP0 : 0 ≤ P := prod_nonneg fun k hk => (hc k (by simp at hk; omega)).1
    have := hstep (j + 1) hj (E + P * X + e (j + 1))
      (by have := he0 (j + 1); have := mul_nonneg hP0 hX0; linarith) (by linarith)
    rw [sum_Ico_succ_top (by omega), prod_range_succ]
    have h5 : c (j + 1) * (E + e (j + 1)) ≤ E + e (j + 1) :=
      mul_le_of_le_one_left (add_nonneg hE0 (he0 _)) (hc (j + 1) hj).2
    nlinarith

theorem prod_one_sub_le_exp (a : ℕ → ℝ) (m : ℕ) (h : ∀ k < m, a k ≤ 1) :
    ∏ k ∈ range m, (1 - a k) ≤ Real.exp (-∑ k ∈ range m, a k) := by
  rw [← sum_neg_distrib, Real.exp_sum]
  refine prod_le_prod₀ (fun k hk => ?_) (fun k _ => ?_)
  · have := h k (mem_range.1 hk); linarith
  · have := Real.add_one_le_exp (-a k); linarith

end PayoffAux

open PayoffAux in
/-- Corollary 3.7 (with Lemma 3.6): a chain in `K = ∏ [μ_i - η, B]`, `0 < η ≤ min (1, ε/16)`, with small join
error and large hazard yields an `ε`-equilibrium with a finite horizon. The regret is `≤ 9ε/16`. -/
theorem Game.epsEq_of_chain (G : Game n) (hO : G.OneShotFacts) (hn : 2 ≤ n) (ε : ℝ) (hε : 0 < ε)
    {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hηε : η ≤ ε / 16)
    (C : G.Chain η (ε / 16)) (hE : C.joinErr ≤ ε / 16)
    (hT : (2 * G.B + ε / 16) * Real.exp (-(C.hazardSum / 2)) ≤ ε / 16) :
    ∃ x : Profile n, G.IsEpsEq x ε ∧ ∃ N, ∀ j, x N j = 1 := by
  classical
  have hr : 0 < ε / 16 := by positivity
  generalize hr_def : ε / 16 = r at *
  have hB := hO.B_ge_one
  have hBpos : 0 < G.B := by linarith
  set m := C.m with hmdef
  have hm : 0 < m := C.hm
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
  obtain ⟨i₀, -, hi₀⟩ := exists_min_image univ (fun i => ∑ j ∈ range m, rivalQ (C.p j) i)
    univ_nonempty
  obtain ⟨ν, hνm, hνQ, hνμ⟩ := hO.mu_approx i₀ η hη
  set Q := rivalQ ν i₀ with hQdef
  have hQ1 : Q ≤ 1 := (hO.rivalQ_mem ν hνm i₀).2
  obtain ⟨L, hL⟩ : ∃ L : ℕ, (1 - Q) ^ L < r / (2 * G.B) :=
    exists_pow_lt_of_lt_one (by positivity) (by linarith)
  have hL' : (1 - Q) ^ L * (2 * G.B) ≤ r := by
    rw [lt_div_iff₀ (by positivity)] at hL; linarith
  let x : Profile n := fun t =>
    if t < m then C.p (m - 1 - t) else if t < m + L then ν else fun _ => 1
  have hxc : ∀ j < m, x (m - (j + 1)) = C.p j := fun j hj => by
    simp only [x, show m - (j + 1) < m by omega, ↓reduceIte]
    congr 1; omega
  have hxb : ∀ s, m ≤ s → s < m + L → x s = ν := fun s h1 h2 => by
    simp only [x, show ¬ s < m by omega, h2, ↓reduceIte]
  have hxN : x (m + L) = fun _ => 1 := by
    simp only [x, show ¬ m + L < m by omega, show ¬ m + L < m + L by omega, ↓reduceIte]
  have hpm : ∀ j < m, IsMixed (C.p j) := fun j hj => hO.E_mixed _ _ (C.hp j hj)
  have hx : IsProfile x := fun t => by
    simp only [x]
    split_ifs with h1 h2
    exacts [hpm _ (by omega), hνm, fun j => by norm_num]
  refine ⟨x, ⟨hx, fun i y hy => ?_⟩, m + L, fun j => by rw [hxN]⟩
  have hx' := isProfile_deviate hx i hy
  obtain ⟨k, hk⟩ := exists_ne i
  have hcN : contProb (deviate x i y (m + L)) = 0 :=
    prod_eq_zero (mem_univ k) (by simp [deviate, Function.update_of_ne hk, hxN])
  have hcN' : contProb (x (m + L)) = 0 := prod_eq_zero (mem_univ k) (by simp [hxN])
  rw [payoff_eq_hv G hx' i _ hcN, payoff_eq_hv G hx i _ hcN']
  have hdev := hv_dev_le G hO hx i hy (m + L + 1) 0
  set Hs : ℕ → ℝ := fun j => hv G x (j + L + 1) (m - j) i with hHs
  set Ds : ℕ → ℝ := fun j => dv G x i (j + L + 1) (m - j) with hDs
  have hHm : Hs m = hv G x (m + L + 1) 0 i := by simp [hHs]
  have hDm : Ds m = dv G x i (m + L + 1) 0 := by simp [hDs]
  have hHrec : ∀ j < m, hv G x (j + 1 + L + 1) (m - (j + 1)) =
      G.Y (hv G x (j + L + 1) (m - j)) (C.p j) := fun j hj => by
    rw [show j + 1 + L + 1 = (j + L + 1) + 1 by ring, hv, show m - (j + 1) + 1 = m - j by omega,
      hxc j hj]
  have hDrec : ∀ j < m, Ds (j + 1) = max (G.quitPay (C.p j) i) (G.contTerm (C.p j) i +
      (1 - rivalQ (C.p j) i) * Ds j) := fun j hj => by
    simp only [hDs]
    rw [show j + 1 + L + 1 = (j + L + 1) + 1 by ring, dv, show m - (j + 1) + 1 = m - j by omega,
      hxc j hj]
  have hz : ∀ j < m, |C.z j i| ≤ r := fun j hj => by
    have := (norm_le_pi_norm (C.z j) i).trans (C.hz j hj)
    rwa [Real.norm_eq_abs] at this
  set e : ℕ → ℝ := fun k => ‖C.v (k - 1) - C.u k‖ with he_def
  have he0 : ∀ k, 0 ≤ e k := fun k => norm_nonneg _
  have he : ∀ j, 1 ≤ j → j < m → |C.v (j - 1) i - C.u j i| ≤ e j := fun j _ _ => by
    have := norm_le_pi_norm (C.v (j - 1) - C.u j) i
    rwa [Real.norm_eq_abs, Pi.sub_apply] at this
  have hjoin : ∑ k ∈ Ico 1 m, e k = C.joinErr := rfl
  have hw0 := (C.hw 0 hm) i
  have hmu := hO.mu_bounds i
  obtain ⟨hz0, hz0'⟩ := abs_le.mp (hz 0 hm)
  have hu0 : C.u 0 i = C.w 0 i + C.z 0 i := rfl
  have hm1 : m - 1 + 1 = m := by omega
  have hTnn : 0 ≤ C.hazardSum :=
    sum_nonneg fun j hj => (hO.hazard_mem _ (hpm j (mem_range.1 hj))).1
  have hq : ∀ k < m, 0 ≤ rivalQ (C.p k) i ∧ rivalQ (C.p k) i ≤ 1 := fun k hk =>
    hO.rivalQ_mem _ (hpm k hk) i
  have hexp : Real.exp (-C.hazardSum) ≤ Real.exp (-(C.hazardSum / 2)) :=
    Real.exp_le_exp.2 (by linarith)
  have hhon : |Hs m - C.v (m - 1) i| ≤ 3 * r := by
    have hrec := rec_aux m (fun j => |Hs (j + 1) - C.v j i|) (fun j => |Hs j - C.u j i|) e
      (fun j => 1 - hazard (C.p j)) r (2 * G.B + r)
      (fun j hj => ⟨by linarith [(hO.hazard_mem _ (hpm j hj)).2],
        by linarith [(hO.hazard_mem _ (hpm j hj)).1]⟩) he0 (by linarith) hr.le
      (fun j hj Y _ hY => by
        have : Hs (j + 1) - C.v j i = (1 - hazard (C.p j)) * (Hs j - C.u j i) -
            (1 - (1 - hazard (C.p j))) * C.z j i := by
          simp only [hHs]
          rw [hHrec j hj]
          simp only [Game.Y, Game.Chain.v, Game.Chain.u, Pi.add_apply, hazard]
          ring
        rw [this]
        exact honest_step (by linarith [(hO.hazard_mem _ (hpm j hj)).2])
          (by linarith [(hO.hazard_mem _ (hpm j hj)).1]) (hz j hj) hY)
      (by
        obtain ⟨h1, h1'⟩ := abs_le.1 (abs_hv_le G hO hx i (L + 1) m)
        simp only [hHs, zero_add, Nat.sub_zero]
        rw [abs_le]; constructor <;> linarith)
      (fun j h1 h2 => by
        obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
        have := he (k + 1) h1 h2
        simp only [Nat.add_sub_cancel] at this ⊢
        linarith [abs_sub_le (Hs (k + 1)) (C.v k i) (C.u (k + 1) i)])
      (m - 1) (by omega)
    rw [hm1, hjoin] at hrec
    have hP := prod_one_sub_le_exp (fun k => hazard (C.p k)) m fun k hk =>
      (hO.hazard_mem _ (hpm k hk)).2
    have h2 := mul_le_mul_of_nonneg_right (hP.trans hexp) (by linarith : 0 ≤ 2 * G.B + r)
    linarith
  have hbest : ∀ X, 0 ≤ X → Ds 0 - C.u 0 i ≤ X →
      Ds m - C.v (m - 1) i ≤ r + C.joinErr + (∏ k ∈ range m, (1 - rivalQ (C.p k) i)) * X := by
    intro X hX0 hX
    have hrec := rec_aux m (fun j => Ds (j + 1) - C.v j i) (fun j => Ds j - C.u j i) e
      (fun j => 1 - rivalQ (C.p j) i) r X
      (fun j hj => ⟨by linarith [(hq j hj).2], by linarith [(hq j hj).1]⟩) he0 hX0 hr.le
      (fun j hj Y hY0 hY => by
        have hv : C.v j i = max (G.quitPay (C.p j) i) (G.contTerm (C.p j) i +
            (1 - rivalQ (C.p j) i) * C.w j i) + C.z j i := by
          simp only [Game.Chain.v, Pi.add_apply]
          rw [hO.Y_eq_max _ _ (C.hp j hj)]
          rfl
        rw [show Ds (j + 1) = _ from hDrec j hj, hv]
        exact best_step (hq j hj).1 (hq j hj).2 (hz j hj) hY0 hY)
      hX
      (fun j h1 h2 => by
        obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
        have := (le_abs_self _).trans (he (k + 1) h1 h2)
        simp only [Nat.add_sub_cancel] at this ⊢
        linarith)
      (m - 1) (by omega)
    rw [hm1, hjoin] at hrec
    exact hrec
  have hfinal : Ds m - Hs m ≤ 9 * r := by
    obtain ⟨h3, h3'⟩ := abs_le.mp hhon
    by_cases hi : i = i₀
    · subst hi
      have hblock : ∀ k ≤ L, dv G x i (k + 1) (m + L - k) ≤ (G.mu i + η) + (1 - Q) ^ k * (2 * G.B) := by
        intro k
        induction k with
        | zero =>
          intro _
          have := dv_le G hO hx i 1 (m + L)
          simp only [pow_zero, one_mul, Nat.sub_zero]
          linarith
        | succ k ih =>
          intro hk
          have ih' := ih (by omega)
          rw [dv, show m + L - (k + 1) + 1 = m + L - k by omega, hxb _ (by omega) (by omega)]
          have hq := le_of_max_le_right hνμ
          have hc := le_of_max_le_left hνμ
          rw [Game.condPay, div_le_iff₀ hνQ] at hc
          have h1 := mul_le_mul_of_nonneg_left ih' (by linarith : 0 ≤ 1 - Q)
          have h2 : 0 ≤ (1 - Q) ^ (k + 1) * (2 * G.B) := by
            have : 0 ≤ 1 - Q := by linarith
            positivity
          refine max_le (by linarith) ?_
          have h3 : G.contTerm ν i + (1 - Q) * dv G x i (k + 1) (m + L - k) ≤
              (G.mu i + η) * Q + (1 - Q) * (G.mu i + η + (1 - Q) ^ k * (2 * G.B)) := by linarith
          calc _ ≤ _ := h3
            _ = (G.mu i + η) + (1 - Q) ^ (k + 1) * (2 * G.B) := by ring
      have hD0 : Ds 0 - C.u 0 i ≤ 4 * r := by
        have := hblock L le_rfl
        simp only [hDs, zero_add, Nat.sub_zero]
        rw [show m + L - L = m by omega] at this
        linarith
      have h1 := hbest (4 * r) (by linarith) hD0
      have hP : ∏ k ∈ range m, (1 - rivalQ (C.p k) i) ≤ 1 :=
        prod_le_one₀ (fun k hk => by linarith [(hq k (mem_range.1 hk)).2])
          (fun k hk => by linarith [(hq k (mem_range.1 hk)).1])
      have h2 := mul_le_mul_of_nonneg_right hP (by linarith : (0 : ℝ) ≤ 4 * r)
      linarith
    · have hD0 : Ds 0 - C.u 0 i ≤ 2 * G.B + r := by
        have := dv_le G hO hx i (L + 1) m
        simp only [hDs, zero_add, Nat.sub_zero]
        linarith
      have h1 := hbest (2 * G.B + r) (by linarith) hD0
      have hsum : C.hazardSum ≤ 2 * ∑ j ∈ range m, rivalQ (C.p j) i := by
        have h4 : C.hazardSum ≤ ∑ j ∈ range m, (rivalQ (C.p j) i + rivalQ (C.p j) i₀) :=
          sum_le_sum fun j hj =>
            hO.hazard_le_rivalQ_add _ (hpm j (mem_range.1 hj)) i i₀ hi
        rw [sum_add_distrib] at h4
        have := hi₀ i (mem_univ i)
        linarith
      have hP : ∏ k ∈ range m, (1 - rivalQ (C.p k) i) ≤ Real.exp (-(C.hazardSum / 2)) :=
        (prod_one_sub_le_exp (fun k => rivalQ (C.p k) i) m fun k hk => (hq k hk).2).trans
          (Real.exp_le_exp.2 (by linarith))
      have h2 := mul_le_mul_of_nonneg_right hP (by linarith : (0 : ℝ) ≤ 2 * G.B + r)
      linarith
  rw [← hHm] at *
  rw [hDm] at hfinal
  linarith

end QG
