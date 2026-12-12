import QuittingGames.OneShot
import QuittingGames.Degree
import QuittingGames.LocalIndex
import QuittingGames.Collar
import QuittingGames.Topology
import QuittingGames.Potential
import QuittingGames.Payoff
import QuittingGames.Brouwer.Deg

/-!
# Main theorem (Theorem 1.1 / Theorem 5.5)
Every quitting game with `n ≥ 2` players has Nash `ε`-equilibria. The degree used in the proof is
the one constructed in `Brouwer/`, so the theorem has no hypothesis beyond `2 ≤ n` and `0 < ε`.
-/

open Finset

noncomputable section

namespace QG

variable {n : ℕ}

/-- The degree constructed in `Brouwer/Deg.lean`. -/
def brouwerDegree (n : ℕ) : DegreeTheory n :=
  ⟨Brouwer.deg, Brouwer.deg_normalization, Brouwer.deg_additivity, Brouwer.deg_homotopy⟩

theorem Game.IsEpsEq.mono {G : Game n} {x : Profile n} {ε ε' : ℝ} (h : G.IsEpsEq x ε)
    (hε : ε ≤ ε') : G.IsEpsEq x ε' :=
  ⟨h.1, fun i y hy => by linarith [h.2 i y hy]⟩

/-- The shift of Theorem 5.5(i): `η ≤ δ`, `0 < η ≤ 1`, and `η < μ_i` whenever `μ_i > 0`
(`η = min {δ, 1, m}`, where `m` is half the smallest positive `μ_i`). -/
theorem Game.exists_shift (G : Game n) {δ : ℝ} (hδ : 0 < δ) : ∃ η, G.Shift η ∧ η ≤ δ := by
  classical
  obtain ⟨m, hm0, hm⟩ : ∃ m : ℝ, 0 < m ∧ ∀ i, 0 < G.mu i → m < G.mu i := by
    rcases isEmpty_or_nonempty (Fin n) with h | h
    · exact ⟨1, one_pos, fun i => (IsEmpty.false i).elim⟩
    · let f : Fin n → ℝ := fun i => if 0 < G.mu i then G.mu i else 1
      have hf : ∀ i, 0 < f i := fun i => by
        by_cases hi : 0 < G.mu i <;> simp [f, hi]
      obtain ⟨i₀, hi₀⟩ := Finite.exists_min f
      refine ⟨f i₀ / 2, half_pos (hf i₀), fun i hi => ?_⟩
      have := hi₀ i
      simp only [f, hi, ite_true] at this
      linarith [hf i₀]
  refine ⟨min (min δ 1) m, ⟨lt_min (lt_min hδ one_pos) hm0,
    (min_le_left _ _).trans (min_le_right _ _), fun i hi => ?_⟩,
    (min_le_left _ _).trans (min_le_left _ _)⟩
  exact (min_le_right _ _).trans_lt (hm i hi)

/-- Theorem 5.5(i): if some `μ_i ≤ 0`, there are `ε`-equilibria with a finite horizon. -/
theorem Game.caseI (G : Game n) (hG : G.Normalized) (hn : 2 ≤ n)
    (hZ : ∃ i, G.mu i ≤ 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ x : Profile n, G.IsEpsEq x ε ∧ ∃ N, ∀ j, x N j = 1 := by
  set D := brouwerDegree n
  have hO := G.oneShotFacts hG hn
  have hI := G.indexFacts D hO
  have hr : (0 : ℝ) < ε / 16 := by positivity
  have hB : (0 : ℝ) < 2 * G.B + ε / 16 := by linarith [hO.B_ge_one]
  set H : ℝ := 2 * Real.log ((2 * G.B + ε / 16) / (ε / 16)) with hHdef
  have hH : (2 * G.B + ε / 16) * Real.exp (-(H / 2)) ≤ ε / 16 := by
    rw [hHdef, show -(2 * Real.log ((2 * G.B + ε / 16) / (ε / 16)) / 2) =
      -Real.log ((2 * G.B + ε / 16) / (ε / 16)) by ring, Real.exp_neg,
      Real.exp_log (div_pos hB hr)]
    field_simp
    exact div_self_le_one _
  by_contra hcon
  obtain ⟨η, hS, hηle⟩ := G.exists_shift hr
  have hbound : ∀ C : G.Chain η (ε / 16), C.joinErr ≤ ε / 16 → C.hazardSum ≤ H := by
    intro C hCE
    by_contra hT
    push Not at hT
    apply hcon
    refine G.epsEq_of_chain hO hn ε hε hS.pos hS.le_one hηle C hCE ?_
    refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hB.le) hH
    linarith
  obtain ⟨V, hV, hdrop⟩ :=
    G.potential hO hI.E_nonempty η hS.pos.le (ε / 16) (ε / 16) H hr hr hbound
  exact G.no_potential D hS hO hI (G.noLocalMin hS hO) hZ V hV hdrop
    (G.collarFact hS hO (G.soloGrad η hO) hZ V hV hdrop)

/-- **Main Theorem.** Every quitting game with `n ≥ 2` players has a Nash `ε`-equilibrium for
every `ε > 0`. -/
theorem main (G : Game n) (hn : 2 ≤ n) (ε : ℝ) (hε : 0 < ε) :
    ∃ x : Profile n, G.IsEpsEq x ε := by
  have hG' : G.normalize.Normalized := fun i => by simp [Game.normalize]
  have hO := G.normalize.oneShotFacts hG' hn
  suffices h : ∃ x, G.normalize.IsEpsEq x ε by
    obtain ⟨x, hx⟩ := h
    exact ⟨x, (G.isEpsEq_normalize_iff x ε).1 hx⟩
  by_cases hZ : ∃ i, G.normalize.mu i ≤ 0
  · obtain ⟨x, hx, -⟩ := G.normalize.caseI hG' hn hZ ε hε
    exact ⟨x, hx⟩
  · push Not at hZ
    by_cases hc : ∃ i, G.normalize.c i ≤ 0
    · obtain ⟨i₀, hi₀⟩ := hc
      obtain ⟨x, hx⟩ := G.normalize.caseII hO hn hZ i₀ hi₀
      exact ⟨x, hx.mono hε.le⟩
    · push Not at hc
      exact ⟨_, (G.normalize.caseIII hO (fun i => (hc i).le)).mono hε.le⟩

end QG
