-- trureturing-ref: 5f1bb01d92f79c036c93b564d2a7931573620ef4
import Target
import D5.S3.QuantumChannels.CoolingMapThermalOperationRefutation

open D5.S3.Quantum.Foundation.FiniteKrausChannel.PhyslibLeaf
open D5.S3.Quantum.Information.NiceErrorBasisNonNormalStabilizer (Pm)
open D5.S3.QuantumChannels.CoolingMapThermalOperationRefutation

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro hequality
  dsimp only [wishpool_target_prop] at hequality
  obtain ⟨n, K, hK, hcomplete, houtput⟩ := instance_cooling
  obtain ⟨m, e, U, hm, henergy, hagree⟩ :=
    (hequality 4 levels (by decide) levels_valid.1 levels_valid.2
      (fun X => MatrixMap.of_kraus K K X)).mp
      ⟨n, K, hK, hcomplete, fun _ => rfl⟩
  have hthermal : thermalOutput e U Pm = sigma :=
    (hagree Pm).symm.trans houtput
  exact thermal_impossible hm e U henergy hthermal
