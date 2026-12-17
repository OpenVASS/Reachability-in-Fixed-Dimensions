import Statements.FailedSelection

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d a b c L V B E M U N p q r s h k X D T S : ℕ} {G w u v g f : List (Arc d)}
    {W F I : Finset (Fin d)} {H : Space d} {x y z : Config d} {α : Row d}
    {A : Chunk d} {e : Arc d} {P : Portion d} {ps : List (Portion d)}
    {Y : Site d} {t l m : List (Site d)} {i : Fin d}
variable {n j : ℕ} {m₀ m₁ m₂ m₃ : List (Stock d)} {α₀ v₀ v₁ : Stock d}

namespace Coarsens

open Selection

theorem append (h : Coarsens m₀ m₁) (g : Coarsens m₂ m₃) :
    Coarsens (m₀++m₂) (m₁++m₃) := by
  induction h with
  | nil => exact g
  | cons _ ih =>
    rw [List.append_assoc,List.cons_append]
    exact .cons ih

theorem single (m : List (Stock d)) : Coarsens m [m.sum] := by
  simpa only [List.append_nil] using Coarsens.cons (u := m) Coarsens.nil

theorem refl (m : List (Stock d)) : Coarsens m m := by
  induction m with
  | nil => exact .nil
  | cons a m ih => simpa using (single [a]).append ih

theorem total (h : Coarsens m₀ m₁) : m₁.sum = m₀.sum := by
  induction h with
  | nil => rfl
  | cons _ ih => rw [List.sum_cons,List.sum_append,ih]

theorem cut (h : Coarsens m₀ m₁) (hs : m₂ <+: m₁) :
    ∃ u, u <+: m₀ ∧ m₂.sum = u.sum := by
  induction h generalizing m₂ with
  | nil =>
    obtain ⟨v,hv⟩ := hs
    obtain ⟨rfl,_⟩ := List.append_eq_nil_iff.mp hv
    exact ⟨[],List.prefix_refl _,rfl⟩
  | @cons u v t h ih =>
    cases m₂ with
    | nil => exact ⟨[],List.nil_prefix,rfl⟩
    | cons a l =>
      obtain ⟨r,he⟩ := hs
      rw [List.cons_append] at he
      obtain ⟨rfl,he'⟩ := List.cons.inj he
      obtain ⟨c,⟨d,hd⟩,hc⟩ := ih (m₂ := l) ⟨r,he'⟩
      exact ⟨u++c,⟨d,by rw [List.append_assoc,hd]⟩,by rw [List.sum_cons,List.sum_append,hc]⟩

theorem abs_sum (m : List (Stock d)) : variation m.sum ≤ (m.map variation).sum := by
  induction m with
  | nil => intro i;simp [variation]
  | cons a m ih =>
    rw [List.map_cons,List.sum_cons,List.sum_cons]
    intro i
    exact (abs_add_le (a i) (m.sum i)).trans (add_le_add le_rfl (ih i))

theorem cost (h : Coarsens m₀ m₁) : (m₁.map variation).sum ≤ (m₀.map variation).sum := by
  induction h with
  | nil => exact le_rfl
  | cons _ ih =>
    rw [List.map_cons,List.sum_cons,List.map_append,List.sum_append]
    exact add_le_add (abs_sum _) ih

theorem bill (h : Coarsens m₀ (t.map Site.move)) :
    billSum t = m₀.sum ∧ (∀ l, l <+: t → ∃ u, u <+: m₀ ∧ billSum l = u.sum) ∧
      (t.map (fun Y => variation Y.move)).sum ≤ (m₀.map variation).sum := by
  refine ⟨h.total,fun _ hl => h.cut (hl.map _),?_⟩
  simpa only [List.map_map,Function.comp_def] using h.cost

end Coarsens
end VASS.Ordinary.Raw.Terminal
