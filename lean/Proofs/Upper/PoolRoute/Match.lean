import Statements.PoolRoute
import Proofs.Upper.TimedSites.Order
import Proofs.Upper.Return.Relabel

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping

variable {d L V B E M U N : ℕ} {G H w u v : List (Arc d)}
    {W F : Finset (Fin d)} {J : Journey d} {x y z : Config d} {i : Fin d}
    {f : ℕ → ℕ} {a : Arc d} {t s : List (Site d)} {Y : Site d}

namespace Matched

theorem enlarge (h : Matched w E t) (hle : E ≤ N) : Matched w N t := by
  have hb : (E : ℝ) ≤ N := by exact_mod_cast hle
  refine ⟨fun i => (h.close i).trans hb,?_⟩
  intro a b he
  obtain ⟨u,v,hu,hv⟩ := h.cuts a b he
  exact ⟨u,v,hu,fun i => (hv i).trans hb⟩

theorem combine (h₁ : ∀ i, |(effect w i : ℝ) - billSum t i| ≤ E)
    (h₂ : ∀ i, |(effect u i : ℝ) - billSum s i| ≤ N) :
    ∀ i, |(effect (w ++ u) i : ℝ) - billSum (t ++ s) i| ≤ (↑(E+N) : ℝ) := by
  intro i
  rw [effect_append,Int.cast_add,Timed.bill_add,Pi.add_apply,Nat.cast_add,abs_le]
  have ha := abs_le.mp (h₁ i)
  have hb := abs_le.mp (h₂ i)
  constructor <;> linarith

theorem append (h : Matched w E t) (k : Matched u N s) :
    Matched (w ++ u) (E+N) (t ++ s) := by
  refine ⟨combine h.close k.close,?_⟩
  intro a b he
  rcases List.append_eq_append_iff.mp he with ⟨c,rfl,hc⟩|⟨c,hc,_⟩
  · obtain ⟨l,r,hl,hr⟩ := k.cuts _ _ hc
    exact ⟨w ++ l,r,by rw [hl,List.append_assoc],combine h.close hr⟩
  · obtain ⟨l,r,hl,hr⟩ := (h.enlarge (Nat.le_add_right E N)).cuts _ _ hc
    exact ⟨l,r ++ u,by rw [hl,List.append_assoc],hr⟩

theorem tiny (hs : t.length ≤ 1) (h : ∀ i, |(effect w i : ℝ) - billSum t i| ≤ E) :
    Matched w E t := by
  refine ⟨h,?_⟩
  rintro a b rfl
  rw [List.length_append] at hs
  cases a with
  | nil => exact ⟨[],w,rfl,by simp [billSum]⟩
  | cons c a =>
    rw [List.length_cons] at hs
    have hb : b = [] := List.length_eq_zero_iff.mp (by omega)
    rw [hb,List.append_nil] at h
    exact ⟨w,[],(List.append_nil _).symm,h⟩

theorem bridge (ha : ∀ i, (a.change i).natAbs ≤ L) : Matched [a] L [] := by
  apply tiny (by simp)
  intro i
  simp only [effect_cons,effect_nil,add_zero,billSum,List.map_nil,List.sum_nil,Pi.zero_apply,sub_zero]
  have he : |a.change i| ≤ (L : ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast ha i
  exact_mod_cast he

theorem nil : Matched ([] : List (Arc d)) 0 [] := tiny (by simp) (by simp [billSum])

end Matched
end VASS.Ordinary.Raw.Terminal
