import Proofs.Upper.ReservedQuiet.Response

/-! Concatenation uses the old stock at the join. Changes of
assignment require permission for each new physical movement,
supplied by the restricted alphabet theorem. -/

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

open Alphabet

theorem Response.append (ha : a ≤ i) (hi : i ≤ b)
    (h₁ : Z.Response G A V T L c j x a i n M h p)
    (h₂ : Z.Response G A V T L c j (x+p.sum) i b k M h q) :
    Z.Response G A V T L c j x a b (n+k) M h (p++q) := by
  intro hn hv u v hu hv' he hz
  let s := min i v
  have hs : u ≤ s := by unfold s;omega
  have hl : s ≤ v := min_le_right ..
  have h₃ : ∀ z ∈ p, z ∈ V ∧ Z.cone.admits z :=
    fun z h => hv z (List.mem_append_left _ h)
  have h₄ : ∀ z ∈ q, z ∈ V ∧ Z.cone.admits z :=
    fun z h => hv z (List.mem_append_right _ h)
  have hb₁ : Budget Z.cone (p++q) p := by
    rw [budget_iff,spent_append]
    exact le_add_of_nonneg_right (spent_nonneg (sum_admitted fun z h => (h₄ z h).2))
  have hb₂ : Budget Z.cone (p++q) q := by
    rw [budget_iff,spent_append]
    exact le_add_of_nonneg_left (spent_nonneg (sum_admitted fun z h => (h₃ z h).2))
  have hp : p.sum ∈ V := Alphabet.sum_mem_space fun z h => (h₃ z h).1
  have left := h₁ (by omega) h₃ u s hu (by unfold s;omega) hs
    (hz.reduce le_rfl hl (by simp) hb₁)
  have right := h₂ (by omega) h₄ s v (min_le_left ..) hv' hl
    (hz.reduce hs le_rfl (by simpa using hp) hb₂)
  rw [units_add,Nat.add_mul]
  exact left.append right (units_nonneg ..) (units_nonneg ..) le_rfl

def policy (Z : Reservation d) (G : List (Arc d)) (A : Chunk d)
    (V : Space d) (T : Finset (Fin d)) (L c j : ℕ) : SelectionRule G A T where
  answer := Z.Response G A V T L c j
  direct := by
    intro x a b n M h m hp _ _ i l hi hl hil hz
    exact hz.quick (units_nonneg ..) (hp i l hi hl hil)
  relax := by
    intro x a b n M h B t m hm ht hp hn hv i l hi hl hil hz
    exact (hp hn hv i l hi hl hil hz).relax le_rfl (Nat.mul_le_mul_left _ hm) hm ht
  append := Response.append
  allowed := some (fun z => z ∈ V ∧ Z.cone.admits z)
  transfer := by
    intro x a b n M h m t he ht hp hn _ i l hi hl hil hz
    have hz' := hz.reduce le_rfl le_rfl (y := x) (by simp)
      (change_budget he (budget_iff.mpr le_rfl))
    exact (hp hn ht i l hi hl hil hz').transfer he

theorem policy_accepts (hv : Visits G A a b cs) (hp : PoolsAt G A cs)
    (hs : Subcones Z.cone cs) (hg : cycleSpace G ≤ H) :
    (Z.policy G A (silentSpace H A.waiting) T L c j).Accepts cs := by
  refine ⟨fun _ => hp,?_⟩
  intro F hF z hz
  obtain ⟨Y,hY,rfl⟩ := (hv.mem hF).2.2.pool 0 (zero_raised G A _) z hz
  exact ⟨silent_site hg hY,hs F hF _ hz⟩

theorem policy_holds
    (hs : (Z.part (units L n)).Plan G A V T x a b m c j M M h) (hn : 1 ≤ n) :
    Z.Response G A V T L c j x a (b+1) n M h m := by
  intro _ _ i l hi hl _ _
  exact (hs.mono hi (by omega)).relax le_rfl (Nat.le_mul_of_pos_left _ hn) le_rfl le_rfl

end Reservation

end VASS.Ordinary.Raw.Terminal.Redemption
