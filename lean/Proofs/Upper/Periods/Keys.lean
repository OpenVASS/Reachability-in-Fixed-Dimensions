import Proofs.Upper.Periods.Divide

namespace VASS.Ordinary.Raw.Plane

open Rounding Journey
variable {d p q b t L T B Q : ℕ} {G H W R w u v : List (Arc d)}
    {x y z : Config d} {S : Finset (Fin d)} {i : Fin d}
    {J K : Journey d} {f : Row d} {P : Sheet d}

variable {r m n M k : ℕ} {c : List (Arc d)}
variable {j l : Fin d} {a : List (Arc d)}
variable {cs ds : List (List (Arc d))} {z₁ z₂ z₃ : Row d}
variable {bs : List (List (List (Arc d)))} {e : Arc d}

open Linear

theorem row_card {s : Finset (Row d)} (hb : ∀ v ∈ s, ∀ i, (v i).natAbs ≤ M) :
    s.card ≤ (2*M+1)^d := by
  let key : ↥s → Fin d → Fin (2*M+1) :=
    fun v i => ⟨(v.val i+M).toNat,by have := hb _ v.property i;omega⟩
  have hi : Function.Injective key := by
    intro v w e
    apply Subtype.ext
    funext i
    have he : (v.val i+M).toNat = (w.val i+M).toNat := congrArg Fin.val (congrFun e i)
    have := hb v.val v.property i
    have := hb w.val w.property i
    omega
  simpa only [Fintype.card_coe,Fintype.card_fun,Fintype.card_fin] using
    Fintype.card_le_of_injective key hi

theorem collect {s : Finset (Row d)} (h : ∀ t ∈ bs, effect t.flatten ∈ s) :
    ∃ n : Row d → ℕ, ∀ i, (bs.map fun t => effect t.flatten i).sum =
      ∑ v ∈ s, (n v : ℤ)*v i := by
  classical
  induction bs with
  | nil => exact ⟨fun _ => 0,by simp⟩
  | cons t bs ih =>
    obtain ⟨n,he⟩ := ih (fun _ g => h _ (List.mem_cons_of_mem _ g))
    refine ⟨fun v => (if effect t.flatten = v then 1 else 0) + n v,?_⟩
    intro i
    simp only [List.map_cons,List.sum_cons,he,Nat.cast_add,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,
      add_mul,Finset.sum_add_distrib,ite_mul,one_mul,zero_mul]
    simp [h t List.mem_cons_self]

def Available (G a : List (Arc d)) (q B : ℕ) (f : Row d) (v : Row d) :=
  ∃ cs, Batch G a B cs ∧ Multiple G a q B cs ∧
    Linear.Aligned f (effect cs.flatten) ∧ effect cs.flatten = v

theorem Schedule.all (h : Schedule G f p a q w k) (hl : G.length ≤ B)
    (s : Finset (Row d)) (hs : ∀ v ∈ s, Available G a q B f v) (n : Row d → ℕ) :
    ∃ u b, Schedule G f p a q u b ∧ b ≤ k + s.card * batchCost B ∧
      ∀ i, effect u i = effect w i + ∑ v ∈ s, (n v : ℤ) * v i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨_,_,h,by simp,by simp⟩
  | @insert v s hv ih =>
    obtain ⟨u,b,hu,hb,he⟩ := ih (fun _ g => hs _ (Finset.mem_insert_of_mem g))
    obtain ⟨cs,hc,hm,ha,eq⟩ := hs v (Finset.mem_insert_self ..)
    obtain ⟨r,b',hr,hb',he'⟩ := hu.divide hl hc hm ha (n v)
    refine ⟨r,b',hr,?_,?_⟩
    · rw [Finset.card_insert_of_notMem hv,Nat.succ_mul];omega
    · intro i
      rw [he',he,eq,Finset.sum_insert hv]
      omega

end VASS.Ordinary.Raw.Plane
