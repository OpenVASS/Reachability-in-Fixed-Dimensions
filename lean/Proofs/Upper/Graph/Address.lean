import Statements.Store

/-! Control numbers for signed finite stores. -/

namespace VASS.Ordinary.Store

variable {d B p q : ℕ} {r : ℤ} {f : Row d} {a b : Arc d} {G : List (Arc d)}

theorem positive (B : ℕ) : 0 < width B := by unfold width;omega

theorem digit_lt (h : r.natAbs ≤ B) : (r+B).toNat < width B := by unfold width;omega

theorem control_pack (p : ℕ) (h : r.natAbs ≤ B) : control B (pack B p r) = p := by
  rw [control,pack,Nat.mul_add_div (positive _),Nat.div_eq_of_lt (digit_lt h),Nat.add_zero]

theorem value_pack (p : ℕ) (h : r.natAbs ≤ B) : value B (pack B p r) = r := by
  rw [value,pack,Nat.mul_add_mod,Nat.mod_eq_of_lt (digit_lt h)]
  omega

theorem value_bound (B p : ℕ) : (value B p).natAbs ≤ B := by
  have := Nat.mod_lt p (positive B)
  unfold value width at *
  omega

theorem pack_back (B p : ℕ) : pack B (control B p) (value B p) = p := by
  unfold pack control value
  have := Nat.div_add_mod p (width B)
  omega

theorem ext (hc : control B p = control B q) (he : value B p = value B q) : p = q :=
  (pack_back B p).symm.trans ((congrArg₂ (pack B) hc he).trans (pack_back B q))

theorem edges_iff : b ∈ edges f B a ↔
    ∃ r : ℤ, r.natAbs ≤ B ∧ (r+pairing f a.change).natAbs ≤ B ∧ liftArc f B a r = b := by
  unfold edges
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨k,hk,he⟩
    rw [List.mem_range] at hk
    dsimp only at he
    split at he
    · rename_i h
      exact ⟨(k : ℤ)-B,by unfold width at hk;omega,h,Option.some.inj he⟩
    · contradiction
  · rintro ⟨r,hr,hg,rfl⟩
    refine ⟨_,List.mem_range.mpr (digit_lt hr),?_⟩
    dsimp only
    rw [show ((r+B).toNat : ℤ) - B = r by omega,if_pos hg]

theorem project_lift (hr : r.natAbs ≤ B) (he : (r+pairing f a.change).natAbs ≤ B) :
    project B (liftArc f B a r) = a := by
  simp only [project,liftArc,control_pack _ hr,control_pack _ he]

theorem lift_mem (ha : a ∈ G) (hr : r.natAbs ≤ B)
    (he : (r+pairing f a.change).natAbs ≤ B) : liftArc f B a r ∈ product G f B :=
  List.mem_flatMap.mpr ⟨a,ha,edges_iff.mpr ⟨r,hr,he,rfl⟩⟩

theorem edge_facts (ha : b ∈ product G f B) :
    project B b ∈ G ∧ value B b.dst = value B b.src + pairing f b.change := by
  obtain ⟨a,he,hb⟩ := List.mem_flatMap.mp ha
  obtain ⟨r,hr,hg,rfl⟩ := edges_iff.mp hb
  rw [project_lift hr hg]
  exact ⟨he,by simp only [liftArc,value_pack _ hg,value_pack _ hr]⟩

theorem length_bound (G : List (Arc d)) (f : Row d) (B : ℕ) :
    (product G f B).length ≤ G.length * width B := by
  induction G with
  | nil => simp [product]
  | cons a g ih =>
    have h : (edges f B a).length ≤ width B :=
      (List.length_filterMap_le _ _).trans List.length_range.le
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm _ (width B)]
    unfold product
    rw [List.flatMap_cons,List.length_append]
    exact Nat.add_le_add h ih

end VASS.Ordinary.Store
