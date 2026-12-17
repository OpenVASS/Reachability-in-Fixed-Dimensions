import Proofs.Transducer.Steps

/-! Live counters have pairwise distinct physical addresses. All spare
registers above the current allocation point are zero. -/

namespace VASS.Printer

open Function

def place : Stack → Stack → Reg → Reg
  | i::l, a::x, b => place l x (update b i a)
  | _, _, b => b

structure Valid (l : Stack) (d : ℕ) (b : Reg) : Prop where
  distinct : l.Nodup
  live : ∀ i ∈ l, i < d
  free : ∀ i ≥ d, b i = 0

variable {i j a c d : ℕ} {l x : Stack} {b : Reg}

theorem Valid.tail (h : Valid (i::l) d b) (a : ℕ) : Valid l d (update b i a) := by
  obtain ⟨_,hl⟩ := List.nodup_cons.mp h.distinct
  refine ⟨hl,fun j hj => h.live j (List.mem_cons_of_mem _ hj),?_⟩
  intro j hj
  have hi := h.live i List.mem_cons_self
  rw [update_of_ne (by omega : j ≠ i),h.free j hj]

theorem Valid.flip (h : Valid (i::j::l) d b) : Valid (j::i::l) d b := by
  obtain ⟨h1,h2⟩ := List.nodup_cons.mp h.distinct
  obtain ⟨h3,h4⟩ := List.nodup_cons.mp h2
  simp only [List.mem_cons,not_or] at h1
  refine ⟨List.nodup_cons.mpr ⟨?_,List.nodup_cons.mpr ⟨h1.2,h4⟩⟩,?_,h.free⟩
  · simp only [List.mem_cons,not_or]; exact ⟨(Ne.symm h1.1),h3⟩
  · intro k hk
    apply h.live
    simpa only [List.mem_cons,or_left_comm] using hk

theorem Valid.fresh (h : Valid l d b) : Valid (d::l) (d+1) b := by
  refine ⟨List.nodup_cons.mpr ⟨fun e => Nat.lt_irrefl d (h.live d e),h.distinct⟩,
    ?_,fun i hi => h.free i (by omega)⟩
  intro i hi
  rcases List.mem_cons.mp hi with rfl | he
  · exact Nat.lt_succ_self _
  · exact Nat.lt_succ_of_lt (h.live i he)

theorem place_other (hi : i ∉ l) : place l x b i = b i := by
  induction l generalizing b x with
  | nil => cases x <;> rfl
  | cons j l ih =>
    cases x with
    | nil => rfl
    | cons a x =>
      simp only [List.mem_cons,not_or] at hi
      rw [place,ih hi.2,update_of_ne hi.1]

theorem place_update (hi : i ∉ l) :
    update (place l x b) i a = place l x (update b i a) := by
  induction l generalizing b x with
  | nil => cases x <;> rfl
  | cons j l ih =>
    cases x with
    | nil => rfl
    | cons a x =>
      simp only [List.mem_cons,not_or] at hi
      rw [place,place,ih hi.2,update_comm hi.1]

theorem Valid.head (h : Valid (i::l) d b) : place (i::l) (a::x) b i = a := by
  rw [place,place_other (List.nodup_cons.mp h.distinct).1,update_self]

theorem Valid.write (h : Valid (i::l) d b) :
    update (place (i::l) (a::x) b) i c = place (i::l) (c::x) b := by
  rw [place,place,place_update (List.nodup_cons.mp h.distinct).1,update_idem]

theorem Valid.exchange (h : Valid (i::j::l) d b) :
    place (j::i::l) (c::a::x) b = place (i::j::l) (a::c::x) b := by
  have he : i ≠ j := fun e => (List.nodup_cons.mp h.distinct).1 (List.mem_cons.mpr (.inl e))
  simp only [place,update_comm he.symm]

theorem Valid.alloc (h : Valid l d b) : place (d::l) (0::x) b = place l x b := by
  have he : update b d 0 = b := by
    simpa only [h.free d le_rfl] using update_eq_self d b
  rw [place,he]

theorem Run.length {p t x y u v w} (h : Run p t x y u v w) : y.length = x.length := by
  induction h <;> simp_all only [List.length_cons,Nat.add_right_cancel_iff]

end VASS.Printer
