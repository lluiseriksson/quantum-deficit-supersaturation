import Lake
open Lake DSL

package quantum_deficit where
  leanOptions := #[
    ⟨`warningAsError, true⟩
  ]

@[default_target]
lean_lib QuantumDeficit where
  roots := #[`QuantumDeficit]
