import Proofs.Upper.FreeTape.Join
import Proofs.Upper.Reward.Free
import Mathlib.Data.Nat.Factorial.Basic

namespace VASS.Ordinary.Raw.Reward.Layers.Tape

open Journey Finset
variable {d p q k n L H M N X Y K : ℕ} {G E w u v c : List (Arc d)}
    {x y z : Config d} {π : Price d} {i j l : Fin d}
    {A B : Tape d} {f g : ℕ → ℕ}

variable {a b : ℕ} {t : ℤ}

theorem weighted (he : ∀ c, SimpleCycle G c →
    (a : ℤ)*effect c i+(b : ℤ)*effect c j = t*cost π.row c)
    (hw : Walk (unpaid π G) p w p) :
    (a : ℤ)*effect w i+(b : ℤ)*effect w j = 0 := by
  have hh := hw.mono (Price.free_subset π _)
  obtain ⟨cs,hc,hperm⟩ := hh.cycles
  have hid : (a : ℤ)*effect cs.flatten i+(b : ℤ)*effect cs.flatten j =
      t*cost π.row cs.flatten := by
    clear hperm
    induction cs with
    | nil => simp
    | cons c cs ih =>
      have h₁ := he _ (hc _ List.mem_cons_self)
      have h₂ := ih (fun _ h => hc _ (List.mem_cons_of_mem _ h))
      rw [List.flatten_cons,effect_append,effect_append,cost_append,mul_add,mul_add,mul_add]
      omega
  rw [← effect_perm hperm,← cost_perm _ hperm,Price.free_cost hw,sub_self,mul_zero] at hid
  exact hid

theorem multiple {z : ℤ} (hp : 0 < p) (hd : z.natAbs ∣ p ∨ z = 0) :
    ∃ r : ℕ, 0 < r ∧ r ≤ p ∧ ∃ s : ℤ, (s = -1 ∨ s = 0 ∨ s = 1) ∧
      (r : ℤ)*z = (p : ℤ)*s := by
  by_cases hz : z = 0
  · exact ⟨1,by decide,hp,0,.inr (.inl rfl),by simp [hz]⟩
  obtain ⟨r,hr⟩ := hd.resolve_right hz
  rw [mul_comm] at hr
  have hl : r ≤ p := by
    rw [hr]
    exact Nat.le_mul_of_pos_right _ (by omega)
  refine ⟨r,by by_contra! h;rw [show r = 0 by omega,zero_mul] at hr;omega,hl,?_⟩
  rcases lt_or_gt_of_ne hz with h|h
  · refine ⟨-1,.inl rfl,?_⟩
    rw [hr,Nat.cast_mul,Int.natCast_natAbs,abs_of_neg h];ring
  · refine ⟨1,.inr (.inr rfl),?_⟩
    rw [hr,Nat.cast_mul,Int.natCast_natAbs,abs_of_pos h,mul_one]

def axes (i j : Fin d) (p q : ℕ) (c : List (Arc d)) :=
  ∃ s : ℤ, (s = -1 ∨ s = 0 ∨ s = 1) ∧ effect c i = (p : ℤ)*s ∧ effect c j = -(q : ℤ)*s

theorem expand (hb : 0 < b) (hr : (effect w i).natAbs ≤ N)
    (he : (a : ℤ)*effect w i+(b : ℤ)*effect w j = 0) :
    ∃ r : ℕ, 0 < r ∧ r ≤ b*Nat.factorial N ∧
      axes i j (b*Nat.factorial N) (a*Nat.factorial N) (copies w r) := by
  have h : (effect w i).natAbs ∣ b*Nat.factorial N ∨ effect w i = 0 := by
    by_cases h₀ : effect w i = 0
    · exact .inr h₀
    exact .inl (dvd_mul_of_dvd_right (Nat.dvd_factorial (by omega) hr) _)
  obtain ⟨r,h₁,h₂,s,hs,h₃⟩ := multiple (Nat.mul_pos hb (Nat.factorial_pos N)) h
  refine ⟨r,h₁,h₂,s,hs,by rw [effect_copies,h₃],?_⟩
  rw [effect_copies,Nat.cast_mul]
  rw [Nat.cast_mul] at h₃
  apply mul_left_cancel₀ (by omega : (b : ℤ) ≠ 0)
  have he' : (b : ℤ)*effect w j = -(a : ℤ)*effect w i := by rw [neg_mul];omega
  calc
    _ = (r : ℤ)*((b : ℤ)*effect w j) := by ring
    _ = -(a : ℤ)*((r : ℤ)*effect w i) := by rw [he'];ring
    _ = _ := by rw [h₃];ring

end VASS.Ordinary.Raw.Reward.Layers.Tape
