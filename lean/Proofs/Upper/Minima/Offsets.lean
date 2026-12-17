import Proofs.Upper.Minima.Paths

/-! Separate the unbounded slack common to all states from a
bounded nonnegative state potential. A tight member in each
group at every state supplies the forward guard implication. -/

namespace VASS.Ordinary.Raw.Minimum

open GuardMap
variable {d p q r k b L M N B R a t : ℕ} {G H W w u v : List (Arc d)}
    {x y z X Y Z : Config d} {i j l : Fin d} {e : Arc d} {s : Stocking d}
    {J K : Journey d} {f : GuardMap d} {g : Fin d → Fin d} {h : Fin d → ℕ}
    {C : Fin k → List (Arc d)}
    {F : ℕ → List (Arc d)} {m : ℕ → Row d}

structure Offsets (g : Fin d → Fin d) (V : ℕ → Row d)
    (m : ℕ → Row d) (o : ℕ → Stocking d) (s : Stocking d) (B : ℕ) : Prop where
  lower : ∀ p i, V p i - m p (g i) = (o p i : ℤ) + s i
  bound : ∀ p i, o p i ≤ 4*B
  tight : ∀ p i, ∃ j, g j = g i ∧ o p j + s j = 0

theorem offsets {V : ℕ → Row d} (hm : ∀ p, AtMin g (V p) (m p))
    (h : ∀ p i, (V p i - V q i).natAbs ≤ B) :
    ∃ o s, Offsets g V m o s B := by
  let Z := fun p i => V p i - m p (g i)
  let s := fun i => (Z q i - 2*(B : ℤ)).toNat
  let o := fun p i => (Z p i - s i).toNat
  have hh (p i) : (s i : ℤ) ≤ Z p i ∧ Z p i ≤ s i + 4*(B : ℤ) := by
    have h₀ := (hm p).le i
    have h₁ := (hm p).change (hm q) (h p) i
    have h₂ := h p i
    unfold s Z
    omega
  have he (p i) : V p i - m p (g i) = (o p i : ℤ) + s i := by
    change Z p i = _
    unfold o
    have := hh p i
    omega
  refine ⟨o,s,he,?_,?_⟩
  · intro p i
    unfold o
    have := hh p i
    omega
  · intro p i
    obtain ⟨j,hj,hj'⟩ := (hm p).eq i
    have ha := he p j
    rw [hj,hj'] at ha
    exact ⟨_,hj,by omega⟩

variable {o : ℕ → Stocking d}

theorem initial (hf : Paths J L F) (hm : ∀ p, AtMin g (value h J.start F p) (m p))
    (ho : Offsets g (value h J.start F) m o s B) (i : Fin d) :
    h i * J.start.stock i = (m J.start.pc (g i)).toNat + o J.start.pc i + s i := by
  obtain ⟨j,hj,he⟩ := (hm J.start.pc).eq i
  have ht := ho.lower J.start.pc i
  simp only [value,hf.start,effect_nil,add_zero,← Int.natCast_mul] at he ht
  omega

theorem independent (hf : Paths J L F) (hh : J.instanceOf.stronglyConnected)
    (hp : Partition J.graph g h) (ho : Offsets g (value h J.start F) m o s B)
    (he : e ∈ J.graph) (hij : g i = g j) :
    (h i : ℤ)*e.change i + o e.src i - o e.dst i =
    (h j : ℤ)*e.change j + o e.src j - o e.dst j := by
  have ha := hf.shift hh hp he hij
  have h₁ := ho.lower e.src i
  have h₂ := ho.lower e.dst i
  have h₃ := ho.lower e.src j
  have h₄ := ho.lower e.dst j
  rw [hij] at h₁ h₂
  omega

end VASS.Ordinary.Raw.Minimum
