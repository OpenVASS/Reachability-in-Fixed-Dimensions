import Proofs.Upper.ReservedInheritance.Slot

/-! Restrict the original reservation along the actual itinerary.
All bridges are crossed with the stock on entry to the next
component. No assumption on the initial stock vector is needed. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Travel Chain Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain

variable {d P L M U a b n h i j k l N z e c B r : ℕ} {G K : List (Arc d)} {A C : Chunk d}
    {H V : Space d} {D T R S W : Finset (Fin d)} {I : Letter d P} {Z : Reservation d}
    {x y : Stock d} {p q t m u v f g s w p' q' u' v' m' : List (Stock d)}
    {α β δ ε σ : ℝ} {cs ds : List (Visit d P)} {F : Visit d P}

open Outer hiding price
open Outer.RankSelection

variable {X Y M' L' h' j' g₀ f₀ n' e' c' l' k' : ℕ} {μ ν : ℕ → ℕ}
    {Z' Z₁ Z₂ : Reservation d} {K₀ H₀ : Space d} {hZ : ℝ}
variable {f' g' w' t' : List (Stock d)} {ρ η : ℝ}
variable {s₀ s₁ t₀ t₁ u₀ v₀ : ℕ} {R₀ : ℕ → ℕ}

namespace Reservation

variable {u₁ v₁ w₁ : List (Arc d)} {J : Journey d} {js : List (Journey d)}
    {bs : List (Arc d)} {a₀ b₀ : Config d}

def AtSlot (Z : Reservation d) (G : List (Arc d)) (A : Chunk d) (V : Space d)
    (T : Finset (Fin d)) (L c j : ℕ) (μ R : ℕ → ℕ) (k : ℕ) :=
  ∀ a b x m, OnSlot G A a b → OfferedList G A a b m →
    Ledger.Paid T x m → Z.Ready G A V T x a b m L →
    (Z.part (units L 1)).Choice G A V T x a b m c j μ R k 1

theorem route (hgo : Z.AtSlot G A (silentSpace H A.waiting) T L c j μ R₀ k)
    (hM : Monotone μ) (hR : Monotone R₀)
    (hg : cycleSpace G ≤ H) (ht : Itinerary js bs a₀ w₁ b₀)
    (hs : ∀ J ∈ js, Slot G J) (hb : bs ⊆ G)
    (hu : Run G A.start u₁ a₀) (he : A.word = (u₁++w₁)++v₁)
    (ho : OfferedList G A u₁.length (u₁.length+w₁.length) m) (hp : Ledger.Paid T x m)
    (hz : Z.Ready G A (silentSpace H A.waiting) T x u₁.length (u₁.length+w₁.length) m L) :
    (Z.part (units L js.length)).Choice G A (silentSpace H A.waiting) T x u₁.length
      (u₁.length+w₁.length) m c j μ R₀ (js.length*k) js.length := by
  induction ht generalizing u₁ m x with
  | last J =>
    have h := hgo _ _ x m ⟨J,u₁,v₁,hs _ List.mem_cons_self,hu,he,rfl,rfl⟩ ho hp hz
    simpa only [List.length_singleton,one_mul] using h
  | @step J js bs e z w y hf ht ih =>
    have hj := hs _ List.mem_cons_self
    obtain ⟨ha,hb⟩ := List.cons_subset.mp hb
    have he' : A.word = (u₁++J.word)++((e::w)++v₁) := by simp [he]
    have hs' : OnSlot G A u₁.length (u₁.length+J.word.length) :=
      ⟨J,u₁,_,hj,hu,he',rfl,rfl⟩
    have h₀ : u₁.length+J.word.length < u₁.length+(J.word++e::w).length := by simp
    obtain ⟨m₁,m₂,rfl,h₁,h₂⟩ := ho.divide (Nat.le_add_right ..) h₀
    have hl := hgo _ _ _ _ hs' h₁ hp.first
      (hz.left h₀.le (h₂.sub (by omega) le_rfl))
    let l := (u₁++J.word)++[e]
    have hl' : l.length = u₁.length+J.word.length+1 := by simp [l,Nat.add_assoc]
    have hend : l.length+w.length = u₁.length+(J.word++e::w).length := by rw [hl'];simp;omega
    have hz' := hz.right (by omega : u₁.length ≤ l.length) (h₁.sub le_rfl h₀.le)
      (Alphabet.sum_mem_space (silent_offers hg h₁))
    have hr := ih (fun _ h => hs _ (List.mem_cons_of_mem _ h)) hb
      (u₁ := l) ((hu.append hj.word).append (Run.single ha hf)) (by simp [he,l])
      (by rw [hend,hl'];exact h₂) hp.last (by rw [hend];exact hz')
    have h := hl.cons hr hM hR (by omega)
    rw [hend] at h
    exact h

theorem interval (hgo : Z.AtSlot G A (silentSpace H A.waiting) T L c j μ R₀ k)
    (hM : Monotone μ) (hR : Monotone R₀) (sc : Scene G A H L)
    (hb : b ≤ A.word.length) (ho : OfferedList G A a b m) (hp : Ledger.Paid T x m)
    (hz : Z.Ready G A (silentSpace H A.waiting) T x a b m L) :
    Z.Choice G A (silentSpace H A.waiting) T x a b m c j μ R₀ ((L+1)*k) (L+1) := by
  have ha : a ≤ b := by cases ho with
    | nil h => exact h
    | cons h h' => exact h.trans h'
  obtain ⟨u,w,v,α,β,he,ha',hb',hu,hw⟩ := Piece.runs sc.run ha hb
  rw [← ha',← hb'] at ho hz ⊢
  obtain ⟨js,bs,hr⟩ := component_split G α w β hw
  have hn := hr.count.trans (Nat.add_le_add_right sc.length 1)
  have h := route hgo hM hR sc.space hr.itinerary hr.slots hr.bridges hu he ho hp hz
  exact (h.widen hz (units_nonneg ..) (units_le hn)).relax (Nat.mul_le_mul_right _ hn)
    (fun _ => le_rfl) (fun _ => Nat.mul_le_mul_right _ hn)

end Reservation

end VASS.Ordinary.Raw.Terminal.Redemption
