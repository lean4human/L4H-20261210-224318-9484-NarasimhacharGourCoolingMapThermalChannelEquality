import Mathlib

open Matrix
open scoped BigOperators Kronecker

def wishpool_target_prop : Prop :=
  let isCoolingKraus {d : ℕ} (K : Matrix (Fin d) (Fin d) ℂ) : Prop :=
    K.IsDiag ∨ ∃ j k : Fin d, j < k ∧ ∃ c : ℂ, K = c • Matrix.single j k 1
  let krausOutput {d n : ℕ} (K : Fin n → Matrix (Fin d) (Fin d) ℂ)
      (X : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
    ∑ a, K a * X * (K a)ᴴ
  let groundSet {m : ℕ} (e : Fin m → ℝ) : Finset (Fin m) := by
    classical
    exact Finset.univ.filter (fun a => ∀ b, e a ≤ e b)
  let groundState {m : ℕ} (e : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℂ :=
    diagonal (fun a => if a ∈ groundSet e then ((groundSet e).card : ℂ)⁻¹ else 0)
  let isEnergyConserving {d m : ℕ} (E : Fin d → ℝ) (e : Fin m → ℝ)
      (U : Matrix (Fin d × Fin m) (Fin d × Fin m) ℂ) : Prop :=
    let H := diagonal (fun p : Fin d × Fin m => ((E p.1 + e p.2 : ℝ) : ℂ))
    U * H = H * U
  let thermalOutput {d m : ℕ} (e : Fin m → ℝ)
      (U : Matrix (Fin d × Fin m) (Fin d × Fin m) ℂ)
      (X : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
    let joint := U * Matrix.kronecker X (groundState e) * Uᴴ
    fun i j => ∑ a : Fin m, joint (i, a) (j, a)
  ∀ (d : ℕ) (E : Fin d → ℝ), 0 < d → StrictMono E →
    (∀ i j k l : Fin d, i < j → k < l → E j - E i = E l - E k →
      i = k ∧ j = l) →
    ∀ Φ : Matrix (Fin d) (Fin d) ℂ → Matrix (Fin d) (Fin d) ℂ,
      (∃ (n : ℕ) (K : Fin n → Matrix (Fin d) (Fin d) ℂ),
        (∀ a, isCoolingKraus (K a)) ∧ (∑ a, (K a)ᴴ * K a) = 1 ∧
          ∀ X, Φ X = krausOutput K X) ↔
      (∃ (m : ℕ) (e : Fin m → ℝ) (U : Matrix.unitaryGroup (Fin d × Fin m) ℂ),
        0 < m ∧ isEnergyConserving E e U ∧ ∀ X, Φ X = thermalOutput e U X)
