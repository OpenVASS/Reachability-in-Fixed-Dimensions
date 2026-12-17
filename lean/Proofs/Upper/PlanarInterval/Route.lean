import Proofs.Upper.PlanarInterval.Append

/-! Pay one request per old component. Include the cuts of
empty components and keep the actual silent entrance on each side
of every bridge. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Linear Linear.Ordered Linear.Grouping Retain

variable {d L M P n a b i j r k p q s h B N T z c f g X : ℕ} {G K : List (Arc d)}
    {A C : Chunk d} {H : Space d} {S W D : Finset (Fin d)}
    {x y : Stock d} {m : List (Stock d)} {R μ : ℕ → ℕ}
    {cs : List (Visit d P)} {t : List (Site d)}
    {l u v w : List (Arc d)} {J : Journey d} {js : List (Journey d)} {bs : List (Arc d)}
    {α β : Config d} {m₁ m₂ : List (Stock d)} {k₁ k₂ n₁ n₂ : ℕ} {ν : ℕ → ℕ}

namespace Piece

def PerSlot (G : List (Arc d)) (A : Chunk d) (H : Space d) (S : Finset (Fin d))
    (μ R : ℕ → ℕ) (k : ℕ) :=
  ∀ a b x m, OnSlot G A a b → OfferedList G A a b m →
    x ∈ silentSpace H A.waiting → Ledger.Paid S x m →
    Selects G A S x a b m μ R k 1

theorem route (hgo : PerSlot G A H S μ R k) (hM : Monotone μ) (hR : Monotone R)
    (hg : cycleSpace G ≤ H) (ht : Itinerary js bs α w β)
    (hs : ∀ J ∈ js, Slot G J) (hb : bs ⊆ G)
    (hu : Run G A.start u α) (he : A.word = (u++w)++v)
    (ho : OfferedList G A u.length (u.length+w.length) m)
    (hx : x ∈ silentSpace H A.waiting) (hp : Ledger.Paid S x m) :
    Selects G A S x u.length (u.length+w.length) m μ R (js.length*k) js.length := by
  induction ht generalizing u m x with
  | last J =>
    have h := hgo _ _ x m ⟨J,u,v,hs _ List.mem_cons_self,hu,he,rfl,rfl⟩ ho hx hp
    simpa only [List.length_singleton,one_mul] using h
  | @step J js bs e z w y hf ht ih =>
    have hj := hs _ List.mem_cons_self
    obtain ⟨ha,hb⟩ := List.cons_subset.mp hb
    have he' : A.word = (u++J.word)++((e::w)++v) := by simp [he]
    have hs' : OnSlot G A u.length (u.length+J.word.length) :=
      ⟨J,u,_,hj,hu,he',rfl,rfl⟩
    have h₀ : u.length+J.word.length < u.length+(J.word++e::w).length := by simp
    obtain ⟨m₁,m₂,rfl,h₁,h₂⟩ := ho.divide (Nat.le_add_right ..) h₀
    have hl := hgo _ _ _ _ hs' h₁ hx hp.first
    have hx' := Submodule.add_mem _ hx (Alphabet.sum_mem_space (silent_offers hg h₁))
    let l := (u++J.word)++[e]
    have hl' : l.length = u.length+J.word.length+1 := by simp [l,Nat.add_assoc]
    have hend : l.length+w.length = u.length+(J.word++e::w).length := by rw [hl'];simp;omega
    have hr := ih (fun _ h => hs _ (List.mem_cons_of_mem _ h)) hb
      (u := l) ((hu.append hj.word).append (Run.single ha hf)) (by simp [he,l])
      (by rw [hend,hl'];exact h₂) hx' hp.last
    have h := Selects.append hM hR hl hr (by omega)
    rw [hend] at h
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm (js.length*k),Nat.add_comm js.length 1]
    exact h

end Piece

end VASS.Ordinary.Raw.Terminal.Outer
