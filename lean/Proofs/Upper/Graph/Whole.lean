import Proofs.Upper.Graph.Size
import Proofs.Upper.Graph.Product
import Proofs.Upper.Graph.Components

/-! For a weak cycle price a product of explicit size suffices for
all runs between fixed endpoints. -/

namespace VASS.Ordinary.Store

variable {d : ℕ} {A : Instance d} {f : Row d} {M B : ℕ}

theorem short_iff (hx : (Linear.read f A.source.stock).natAbs ≤ B)
    (hb : ∀ w, Run A.graph A.source w A.target → InBox A.graph f B A.source w)
    (n : ℕ) : Short (liftInstance A f B) n ↔ Short A n := by
  constructor
  · rintro ⟨u,hu,he⟩
    have h := (product_correct A.graph f B A.source A.target (u.map (project B))).mpr
      ⟨hx,u,hu,rfl⟩
    exact ⟨_,h.1,by simpa using he⟩
  · rintro ⟨w,hw,he⟩
    obtain ⟨u,hu,rfl⟩ := forward hw (hb w hw)
    exact ⟨u,hu,by simpa using he⟩

theorem eq_reach_of_short {A H : Instance d} (h : ∀ n, Short H n ↔ Short A n) :
    Reachable H ↔ Reachable A := by
  constructor
  · rintro ⟨w,hw⟩
    exact ((h w.length).mp ⟨w,hw,le_rfl⟩).reachable
  · rintro ⟨w,hw⟩
    exact ((h w.length).mpr ⟨w,hw,le_rfl⟩).reachable

theorem whole_product : WholeProduct := by
  intro d A f M hn hm B H
  have hx : (Linear.read f A.source.stock).natAbs ≤ B :=
    (le_max_left _ _).trans (Nat.le_add_right _ _)
  have hy : (Linear.read f A.target.stock).natAbs ≤ B :=
    (le_max_right _ _).trans (Nat.le_add_right _ _)
  have h : ∀ n, Short H n ↔ Short A n :=
    short_iff hx fun _ e => hn.box e hm
  exact ⟨eq_reach_of_short h,h,length_bound ..,instance_size A hx hy,
    fun _ _ hw => cycle_zero (List.Subset.refl _) hw⟩

end VASS.Ordinary.Store
