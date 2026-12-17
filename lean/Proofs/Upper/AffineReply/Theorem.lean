import Proofs.Upper.AffineReply.Scans
import Proofs.Upper.NestedCarry.Theorem

namespace VASS.Ordinary

open Raw.Terminal.Mixed

theorem even_from_affine : EvenFromAffine :=
  fun h => even_from_batches (Pair.nested_batches (Pair.scans_affine h))

end VASS.Ordinary
