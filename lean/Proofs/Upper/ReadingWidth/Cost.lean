import Statements.ReadingWidth
import Proofs.Upper.KernelRoom.Theorem

/-! The product receives a local size bound in L+s. Its alphabet and
the resulting number of scale tests have a separate bound in n. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping

variable {d P L B U E s h r k c n p q : ℕ} {J V W : Finset (Fin d)} {H : Space d}
  {G K w : List (Arc d)} {Z : Journey d} {x y : Config d} {A : Chunk d}
  {C : Chunk d} {t : List (Chunk d)} {R : ℕ → ℕ}
  {m : List (Stock d)} {α : Stock d} {β : Stock d}
variable {b a g z M T N : ℕ}

variable {I D : Finset (Fin d)} {f : ℕ → ℕ}
variable {i : Fin d} {ξ η : Stocking d} {u v : List (Arc d)} {a' : Arc d}

namespace Reading

private structure Input (e : ℕ) where
  d : ℕ
  n : ℕ
  L : ℕ
  P : ℕ
  s : ℕ
  B : ℕ
  dim : d ≤ n
  labels : P ≤ n
  dim' : d ≤ L
  labels' : P ≤ L
  entry : B ≤ elementary e n
  localBound : B ≤ s

theorem within {α : Type} {F : Bounds.Family α} {D P B : α → ℕ}
    (hd : Bounds.Within F D) (hp : Bounds.Within F P) (hb : Bounds.Within F B) :
    Bounds.Within F (fun x => readingBound (D x) (P x) (B x)) := by
  have h := (hb.add (.const 1)).pow hd
  exact (hp.mul h).mul h

theorem budget (e v g : ℕ) :
    ∃ l u, ∀ d n L P s B, d ≤ n → P ≤ n → d ≤ L → P ≤ L → B ≤ elementary e n → B ≤ s →
      let Q := readingBound d P B
      elementary g (d+Q) ≤ elementary l n ∧
      L + storedSize d L s + elementary v (L+s) + Q ≤ elementary u (L+s) := by
  let A := Input e
  have hn := elementary_start (Input.n (e := e))
  have hd := hn.lower Input.dim
  have hp := hn.lower Input.labels
  have hb := (hn.elementary e).lower Input.entry
  obtain ⟨l,hl⟩ := (hd.add (within hd hp hb)).elementary g
  let X := fun a : A => a.L+a.s
  have h := elementary_start X
  have hL : Bounds.Within (elementaryFamily X) Input.L := h.lower fun _ => Nat.le_add_right ..
  have hs : Bounds.Within (elementaryFamily X) Input.s := h.lower fun _ => Nat.le_add_left ..
  have hd' := hL.lower Input.dim'
  have hp' := hL.lower Input.labels'
  have hb' := hs.lower Input.localBound
  obtain ⟨u,hu⟩ := ((hL.add (Placed.storeBound hd' hL hs)).add (h.elementary v)).add
    (within hd' hp' hb')
  refine ⟨l,u,?_⟩
  intro d n L P s B h₁ h₂ h₃ h₄ h₅ h₆ _
  let a : A := ⟨d,n,L,P,s,B,h₁,h₂,h₃,h₄,h₅,h₆⟩
  exact ⟨hl a,hu a⟩

end Reading
end VASS.Ordinary.Raw.Terminal.Outer
