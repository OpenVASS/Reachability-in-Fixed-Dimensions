import Proofs.Upper.EvenMachine.Tape
import Proofs.Upper.EvenHard.Theorem

namespace VASS.Ordinary

/-- Unconditional completeness at exactly half the physical
dimension, for every even dimension at least six. -/
theorem even_complete : EvenComplete :=
  fun d hd he => ⟨EvenMachine.binary_membership d hd he,EvenMachine.binary_hard d hd he⟩

end VASS.Ordinary
