import QuittingGames

/-!
# Statement audit for `QG.main` (not part of the library)

Run from the `lean/` folder, after `lake build`:

    lake env lean ../StatementAudit.lean

1. It prints the main theorem, every definition its statement depends on, and the axioms it uses.
2. It proves that these definitions are not vacuous. In particular, `Game.payoff` takes the right values on simple
   profiles, so no junk value of `tsum` or `iInf` can make `IsEpsEq` trivially true. And "never quit" is *not* a
   `1/2`-equilibrium of a simple two-player game.
-/

open Finset

/-! ## 1. The statement and its definitions -/

#check @QG.main
#print QG.Game
#print QG.Profile
#print QG.Vec
#print QG.IsProfile
#print QG.IsMixed
#print QG.deviate
#print QG.survive
#print QG.contProb
#print QG.probSet
#print QG.Game.stagePay
#print QG.Game.payoff
#print QG.Game.IsEpsEq
#print axioms QG.main

/-! ## 2. Sanity checks -/

noncomputable section

namespace QG.Audit

variable {n : ℕ}

theorem probSet_zero_of_nonempty {S : Finset (Fin n)} (hS : S.Nonempty) :
    probSet (0 : Vec n) S = 0 := by
  obtain ⟨j, hj⟩ := hS
  unfold probSet
  rw [Finset.prod_eq_zero hj (by simp), zero_mul]

theorem contProb_zero : contProb (0 : Vec n) = 1 := by simp [contProb]

/-- Nobody ever quits: the payoff is `c i`. -/
theorem payoff_const_zero (G : Game n) (i : Fin n) :
    G.payoff (fun _ _ => 0) i = G.c i := by
  have hs : ∀ t, survive (n := n) (fun _ _ => (0 : ℝ)) t = 1 := by
    intro t
    simp [survive, show (fun _ : Fin n => (0:ℝ)) = (0 : Vec n) from rfl, contProb_zero]
  simp [Game.payoff, hs]

theorem stagePay_one (G : Game n) (i : Fin n) :
    G.stagePay (fun _ => (1:ℝ)) i = G.r univ i := by
  unfold Game.stagePay
  rw [Finset.sum_eq_single_of_mem (univ : Finset (Fin n))
    (by simp [Finset.univ_nonempty_iff.mpr ⟨i⟩])]
  · simp [probSet]
  · intro S _ hS
    have : (univ \ S).Nonempty := by
      rw [← Finset.ne_empty_iff_nonempty]
      intro h
      apply hS
      rw [Finset.sdiff_eq_empty_iff_subset] at h
      exact Finset.eq_univ_of_forall (fun x => h (Finset.mem_univ x))
    obtain ⟨j, hj⟩ := this
    unfold probSet
    rw [Finset.prod_eq_zero hj (by simp)]; simp

/-- Everybody quits at stage 0: the payoff is `r univ i`. -/
theorem payoff_all_quit (G : Game n) (i : Fin n) :
    G.payoff (fun t _ => if t = 0 then 1 else 0) i = G.r univ i := by
  have h0 : ∀ t, 0 < t →
      survive (fun t (_ : Fin n) => (if t = 0 then (1:ℝ) else 0)) t = 0 := by
    intro t ht
    unfold survive
    apply Finset.prod_eq_zero (i := 0) (by simpa using ht)
    simp [contProb]
    intro h; subst h; exact i.elim0
  have hnn : ∀ t, 0 ≤ survive (fun t (_ : Fin n) => (if t = 0 then (1:ℝ) else 0)) t := by
    intro t
    unfold survive
    apply Finset.prod_nonneg
    intro s _
    unfold contProb
    apply Finset.prod_nonneg
    intro j _
    by_cases h : s = 0 <;> simp [h]
  have hinf : (⨅ t, survive (fun t (_ : Fin n) => (if t = 0 then (1:ℝ) else 0)) t) = 0 := by
    apply le_antisymm
    · calc _ ≤ survive (fun t (_ : Fin n) => (if t = 0 then (1:ℝ) else 0)) 1 :=
            ciInf_le ⟨0, by rintro _ ⟨t, rfl⟩; exact hnn t⟩ 1
        _ = 0 := h0 1 one_pos
    · exact le_ciInf hnn
  unfold Game.payoff
  rw [hinf, zero_mul, add_zero, tsum_eq_single 0]
  · simp [survive]
    exact stagePay_one G i
  · intro t ht
    rw [h0 t (Nat.pos_of_ne_zero ht)]; simp

/-- A two-player game: `r S i = 1` if `i` quits alone, else `0`; `c = 0`. -/
def g0 : Game 2 where
  r S i := if S = {i} then 1 else 0
  c _ := 0

/-- Player 0 quits at stage 0 and never afterwards. -/
def y0 : ℕ → ℝ := fun t => if t = 0 then 1 else 0

theorem payoff_deviate_g0 :
    g0.payoff (deviate (fun _ _ => 0) 0 y0) 0 = 1 := by
  have h0 : ∀ t, 0 < t → survive (deviate (n := 2) (fun _ _ => (0:ℝ)) 0 y0) t = 0 := by
    intro t ht
    unfold survive
    apply Finset.prod_eq_zero (i := 0) (by simpa using ht)
    simp [contProb, deviate, y0, Fin.prod_univ_two]
  have hnn : ∀ t, 0 ≤ survive (deviate (n := 2) (fun _ _ => (0:ℝ)) 0 y0) t := by
    intro t
    unfold survive
    apply Finset.prod_nonneg
    intro s _
    unfold contProb
    apply Finset.prod_nonneg
    intro j _
    by_cases h : s = 0 <;> fin_cases j <;> simp [deviate, y0, h]
  have hinf : (⨅ t, survive (deviate (n := 2) (fun _ _ => (0:ℝ)) 0 y0) t) = 0 := by
    apply le_antisymm
    · calc _ ≤ survive (deviate (n := 2) (fun _ _ => (0:ℝ)) 0 y0) 1 :=
            ciInf_le ⟨0, by rintro _ ⟨t, rfl⟩; exact hnn t⟩ 1
        _ = 0 := h0 1 one_pos
    · exact le_ciInf hnn
  have hst : g0.stagePay (deviate (n := 2) (fun _ _ => (0:ℝ)) 0 y0 0) 0 = 1 := by
    have : deviate (fun _ _ => (0:ℝ)) 0 y0 0 = ![1, 0] := by
      funext j; fin_cases j <;> simp [deviate, y0]
    rw [this]
    simp [Game.stagePay, probSet, g0]
    have : (univ : Finset (Fin 2)) \ {0} = {1} := by decide
    rw [this]; simp
  unfold Game.payoff
  rw [hinf, zero_mul, add_zero, tsum_eq_single 0]
  · simp [survive, hst]
  · intro t ht
    rw [h0 t (Nat.pos_of_ne_zero ht)]; simp

/-- "Never quit" is not a `1/2`-equilibrium of `g0`: player 0 gains `1` by quitting at stage 0. -/
theorem not_eq_never : ¬ g0.IsEpsEq (fun _ _ => 0) (1/2) := by
  intro h
  have := h.2 0 y0 (fun t => by unfold y0; split_ifs <;> norm_num)
  rw [payoff_deviate_g0, payoff_const_zero] at this
  simp [g0] at this
  norm_num at this

/-- The main theorem applied to `g0`: some profile is a `1/2`-equilibrium (so it is not "never quit"). -/
example : ∃ x, g0.IsEpsEq x (1/2) := QG.main g0 le_rfl (1/2) (by norm_num)

end QG.Audit

#print axioms QG.Audit.not_eq_never
