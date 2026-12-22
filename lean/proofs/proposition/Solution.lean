-- trureturing-ref: 5f1bb01d92f79c036c93b564d2a7931573620ef4
import Target
import D5.S3.QuantumChannels.CoolingMapThermalOperationRefutation

open Matrix
open scoped BigOperators
open D5.S3.Quantum.Information.NiceErrorBasisNonNormalStabilizer (Pm)
open D5.S3.QuantumChannels.CoolingMapThermalOperationRefutation

/-- The upstream Kraus map applied to a matrix is the explicit Kraus sum. -/
private theorem of_kraus_self_apply {d n : ℕ} (K : Fin n → Matrix (Fin d) (Fin d) ℂ)
    (X : Matrix (Fin d) (Fin d) ℂ) :
    D5.S3.Quantum.Foundation.FiniteKrausChannel.PhyslibLeaf.MatrixMap.of_kraus K K X =
      ∑ a, K a * X * (K a)ᴴ := by
  simp only [D5.S3.Quantum.Foundation.FiniteKrausChannel.PhyslibLeaf.MatrixMap.of_kraus,
    LinearMap.coe_sum, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply]

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro hequality
  dsimp only [wishpool_target_prop] at hequality
  obtain ⟨n, K, hK, hcomplete, houtput⟩ := instance_cooling
  let Φ (X : Matrix (Fin 4) (Fin 4) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
    ∑ a, K a * X * (K a)ᴴ
  have hPhiPm : Φ Pm = sigma := by
    rw [← houtput, of_kraus_self_apply]
  obtain ⟨m, e, U, hm, henergy, hagree⟩ :=
    (hequality 4 levels (by decide) levels_valid.1 levels_valid.2 Φ).mp (by
      refine ⟨n, K, ?_, hcomplete, ?_⟩
      · intro a
        change IsCoolingKraus (K a)
        exact hK a
      · intro X
        rfl)
  change IsEnergyConserving levels e U at henergy
  have hagreePm := hagree Pm
  change Φ Pm = thermalOutput e U Pm at hagreePm
  exact thermal_impossible hm e U henergy (hagreePm.symm.trans hPhiPm)
