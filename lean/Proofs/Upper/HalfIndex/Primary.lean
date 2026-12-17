import Proofs.Upper.EvenHalf.Theorem
import Proofs.Upper.BinaryInput.Program

/-! A uniform ceiling bound in all dimensions from five, and a
single binary program using the sharp even index from six. -/

namespace VASS.Ordinary

theorem ceiling_bound : CeilingBound := even_bound.ceiling

theorem ceiling_search : SearchBound allCases ceilingIndex := even_bound.general_search

theorem binary_half :
    Binary.EncodedSearch (fun d => 6 ≤ d ∧ d % 2 = 0) floorIndex ∧
    Binary.EncodedSearch (fun d => 5 ≤ d) ceilingIndex :=
  Binary.half_dimension even_bound

theorem binary_all : Binary.EncodedSearch (fun _ => True) WidthPadding.index :=
  Binary.all_words even_bound

theorem binary_upper : Binary.WordUpper := Binary.word_upper_of_even even_bound

end VASS.Ordinary
