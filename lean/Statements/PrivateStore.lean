import Statements.PolarResponse
import Statements.StoredChunk
import Statements.Store

/-! HD §3 after a failed pool test. Store a single bounded waiting row
over the whole prefix. All private returns are retained, including
ones using edges outside the actual run. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Linear Linear.Ordered Linear.Grouping

structure PrivateStore {d : ℕ} (G : List (Arc d)) (A : Chunk d) (H : Space d)
    (i : Fin d) (n B : ℕ) (K : List (Arc d)) (C : Chunk d) : Prop
    extends OfferStore G A K C where
  run : Run K C.start C.word C.finish
  length : K.length ≤ G.length * Store.width B
  count : C.word.length = n
  start : C.start.stock = A.start.stock
  word : C.word.map (Travel.relabel (Store.control B)) = A.word.take n
  exactMap : ExactMap G K (Store.control B) {i}
  active : C.waiting = working (silentSpace H {i}) A.waiting
  space : cycleSpace K ≤ silentSpace H {i}
  projected : rankOn (silentSpace H {i}) C.waiting + 1 ≤ rankOn H A.waiting
  silent : silentSpace (silentSpace H {i}) C.waiting = silentSpace H A.waiting
  letters : NoOpposite G {i} → ∀ P, Alphabet G P → Alphabet K P

def StoreFailure : Prop :=
  ∀ {d n T B : ℕ} (G : List (Arc d)) (A : Chunk d) (H : Space d) (i : Fin d),
    Run G A.start A.word A.finish → cycleSpace G ≤ H → Responsive A.waiting H →
    n ≤ A.word.length → T ≤ B →
    i ∈ Unraised G A.waiting A.start.pc (marking A.start) T (A.word.take n) →
    ∃ K C, PrivateStore G A H i n B K C

end VASS.Ordinary.Raw.Terminal.Outer
