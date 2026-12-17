import Statements.EvenEncoding
import Proofs.Upper.BinaryInput.Codec

namespace VASS.Ordinary.EvenMachine

variable {d e : ℕ} {A : Instance d} {B : Instance e} {w : Word}

theorem pack_eq (A : Instance d) : pack A = Binary.encodeInstance A := by
  rfl'

theorem decode_pack (A : Instance d) :
    Binary.decodeInstance (pack A) = some ⟨d,A⟩ := by
  rw [pack_eq, Binary.decode_encode]

theorem size_bounds (A : Instance d) :
    A.size ≤ (pack A).length ∧ (pack A).length ≤ 2*(A.size+1) := by
  rw [pack_eq]
  exact Binary.encode_size_bounds _

theorem sigma_inj (h : pack A = pack B) :
    (⟨d,A⟩ : Σ j, Instance j) = ⟨e,B⟩ :=
  Option.some.inj ((decode_pack A).symm.trans ((congrArg Binary.decodeInstance h).trans
    (decode_pack B)))

theorem width_eq (h : pack A = pack B) : d = e := congrArg Sigma.fst (sigma_inj h)

theorem pack_inj : Function.Injective (pack (d := d)) := by
  intro A A' h
  simpa using sigma_inj h

theorem language_pack (A : Instance d) : language d (pack A) ↔ Reachable A := by
  constructor
  · rintro ⟨B,he,h⟩
    exact pack_inj he ▸ h
  · exact fun h => ⟨A,rfl,h⟩

theorem code_properties : CodeProperties :=
  ⟨fun _ => size_bounds,fun _ _ _ _ => width_eq,fun _ => language_pack⟩

end VASS.Ordinary.EvenMachine
