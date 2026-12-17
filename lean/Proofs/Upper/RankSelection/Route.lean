import Proofs.Upper.RankSelection.Piece

/-! Apply the one-component choices to an arbitrary interval of
cuts. The entrance on the far side of a bridge remains silent. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Chain Linear Linear.Ordered Linear.Grouping Linear.Ledger
open Retain Greedy Redemption

namespace RankSelection

variable {d L M P n a b i j r k p q s h B N z c f g X Y e l w t u v : ℕ}
    {G K : List (Arc d)} {A C : Chunk d} {H V : Space d} {S T W D : Finset (Fin d)}
    {x y : Stock d} {m m' m₁ m₂ : List (Stock d)} {R μ ν : ℕ → ℕ}
    {cs ds : List (Visit d P)} {F : Visit d P} {α : ℝ}

variable {u v w : List (Arc d)} {J : Journey d} {js : List (Journey d)} {bs : List (Arc d)}
    {α β : Config d}

def AtSlot (G : List (Arc d)) (A : Chunk d) (H : Space d) (S : Finset (Fin d))
    (c j : ℕ) (μ R : ℕ → ℕ) (k : ℕ) :=
  ∀ a b x m, OnSlot G A a b → OfferedList G A a b m →
    x ∈ silentSpace H A.waiting → Ledger.Paid S x m →
    Choice G A S x a b m c j μ R k 1

theorem route (hgo : AtSlot G A H S c j μ R k) (hM : Monotone μ) (hR : Monotone R)
    (hg : cycleSpace G ≤ H) (ht : Itinerary js bs α w β)
    (hs : ∀ J ∈ js, Slot G J) (hb : bs ⊆ G)
    (hu : Run G A.start u α) (he : A.word = (u++w)++v)
    (ho : OfferedList G A u.length (u.length+w.length) m)
    (hx : x ∈ silentSpace H A.waiting) (hp : Ledger.Paid S x m) :
    Choice G A S x u.length (u.length+w.length) m c j μ R (js.length*k) js.length := by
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
    have h := Choice.append hM hR hl hr (by omega)
    rw [hend] at h
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm (js.length*k),Nat.add_comm js.length 1]
    exact h

theorem interval (hgo : AtSlot G A H S c j μ R k) (hM : Monotone μ) (hR : Monotone R)
    (hg : cycleSpace G ≤ H) (hl : G.length ≤ L) (hw : Run G A.start A.word A.finish)
    (hb : b ≤ A.word.length) (ho : OfferedList G A a b m)
    (hx : x ∈ silentSpace H A.waiting) (hp : Ledger.Paid S x m) :
    Choice G A S x a b m c j μ R ((L+1)*k) (L+1) := by
  have ha : a ≤ b := by cases ho with
    | nil h => exact h
    | cons h h' => exact h.trans h'
  obtain ⟨u,w,v,α,β,he,ha',hb',hu,hw⟩ := Piece.runs hw ha hb
  rw [← ha',← hb'] at ho ⊢
  obtain ⟨js,bs,hr⟩ := component_split G α w β hw
  have hn := hr.count.trans (Nat.add_le_add_right hl 1)
  exact (route hgo hM hR hg hr.itinerary hr.slots hr.bridges hu he ho hx hp).relax
    (Nat.mul_le_mul_right _ hn) (fun _ => le_rfl) (fun _ => Nat.mul_le_mul_right _ hn)

end RankSelection
end VASS.Ordinary.Raw.Terminal.Outer
