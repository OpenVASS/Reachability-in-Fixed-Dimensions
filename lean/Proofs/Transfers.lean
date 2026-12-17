import Proofs.Frame

/-!
Basic transitions on nonnegative counters. Simultaneous changes use a
sequence of unit paths on disjoint coordinates, so no intermediate state
can change the enabledness of the remaining changes.
-/

namespace VASS

open Action

infixr:75 " ⊗ₐ " => Action.tensor
infixr:65 " ;;ₐ " => Action.seq
infixr:60 " ∣ₐ " => Action.alt

def put (n : ℕ) : Action ℕ := fun x y => y = x + n
def take (n : ℕ) : Action ℕ := fun x y => x = y + n
abbrev keep {A : Type} : Action A := Eq

def one (v : Vec Unit) := v ()

variable {A B X : Type} {V : (X → ℕ) → Prop}

theorem put_rep (a n : ℕ) : (put a).rep n = put (a * n) := by
  funext x y
  apply propext
  induction n generalizing x with
  | zero => simp [rep, put, eq_comm]
  | succ n ih =>
    rw [rep]
    simp only [seq,ih,put,Nat.mul_succ]
    constructor
    · rintro ⟨z,rfl,rfl⟩; omega
    · intro h
      exact ⟨_,rfl,by omega⟩

theorem take_rep (a n : ℕ) : (take a).rep n = take (a * n) := by
  funext x y
  apply propext
  induction n generalizing x with
  | zero => simp [rep,take]
  | succ n ih =>
    rw [rep]
    simp only [seq,ih,take,Nat.mul_succ]
    constructor
    · rintro ⟨z,e,h⟩; omega
    · intro h
      exact ⟨_,by omega,rfl⟩

theorem keep_rep (n : ℕ) : (keep (A := A)).rep n = keep := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rep,ih]
    funext a b
    simp [keep,seq]

theorem tensor_rep (p : Action A) (q : Action B) (n : ℕ) :
    (p ⊗ₐ q).rep n = p.rep n ⊗ₐ q.rep n := by
  induction n with
  | zero =>
    funext x y
    exact propext Prod.ext_iff
  | succ n ih =>
    rw [rep,ih,rep,rep]
    funext x y
    apply propext
    constructor
    · rintro ⟨z,⟨a,b⟩,c,d⟩
      exact ⟨⟨_,a,c⟩,_,b,d⟩
    · rintro ⟨⟨a,h,h'⟩,b,k,k'⟩
      exact ⟨(a,b),⟨h,k⟩,h',k'⟩

theorem put_one : Writes V one (fun _ => put 1) := by
  apply Writes.const (.act (.inc ()))
  refine ⟨fun _ _ h => h.1,?_⟩
  intro x y h
  exact ⟨fun _ => y,⟨h,by rintro ⟨⟩ hi; exact (hi rfl).elim⟩,rfl⟩

theorem take_one : Writes V one (fun _ => take 1) := by
  apply Writes.const (.act (.dec ()))
  refine ⟨fun _ _ h => h.1,?_⟩
  intro x y h
  exact ⟨fun _ => y,⟨h,by rintro ⟨⟩ hi; exact (hi rfl).elim⟩,rfl⟩

theorem put_write {n : X → ℕ} (h : Arithmetic V n) : Writes V one (fun x => put (n x)) := by
  apply (put_one.copies h).congr
  simp [put_rep]

theorem take_write {n : X → ℕ} (h : Arithmetic V n) : Writes V one (fun x => take (n x)) := by
  apply (take_one.copies h).congr
  simp [take_rep]

theorem put_fixed (n : ℕ) : Writes V one (fun _ => put n) := put_write (.const _)
theorem take_fixed (n : ℕ) : Writes V one (fun _ => take n) := take_write (.const _)
theorem idle : Writes V one (fun _ => keep) := Writes.skip

def read2 := pairRead one one
def read3 := pairRead one read2
def read4 := pairRead one read3

abbrev Pair := ℕ × ℕ
abbrev Triple := ℕ × ℕ × ℕ
abbrev Quad := ℕ × ℕ × ℕ × ℕ

def tot2 (p : Pair) : ℕ := p.1 + p.2
def tot3 (p : Triple) : ℕ := p.1 + p.2.1 + p.2.2

def forward : Action Pair := take 1 ⊗ₐ put 1
def backward : Action Pair := put 1 ⊗ₐ take 1

theorem forward_write : Writes V read2 (fun _ => forward) := take_one.tensor put_one
theorem backward_write : Writes V read2 (fun _ => backward) := put_one.tensor take_one

theorem forward_rep (n : ℕ) (u v : Pair) :
    forward.rep n u v ↔ u.1 = v.1 + n ∧ v.2 = u.2 + n := by
  simp only [forward,tensor_rep,take_rep,put_rep,Nat.one_mul,tensor,take,put]

theorem backward_star (u v : Pair) :
    backward.star u v ↔ ∃ n, v.1 = u.1 + n ∧ u.2 = v.2 + n := by
  simp only [star_iff,backward,tensor_rep,take_rep,put_rep,Nat.one_mul,tensor,take,put]

/-- First gather to the first slot, then return one token per invocation
of the body. The body uses disjoint counters. -/
def weak (p : Action A) : Action (Pair × A) :=
  (backward.star ⊗ₐ keep) ;;ₐ (forward ⊗ₐ p).star

theorem weak_write {ι : Type} {a : Vec ι → A} {p : X → Action A}
    (h : Writes V a p) : Writes V (pairRead read2 a) (fun x => weak (p x)) :=
  (backward_write.star.tensor Writes.skip).seq (forward_write.tensor h).star

theorem weak_sound {p : Action A} {x y : Pair × A} (h : weak p x y) :
    tot2 x.1 = tot2 y.1 ∧ p.bounded (tot2 x.1) x.2 y.2 := by
  obtain ⟨⟨b,t⟩,⟨hg,ht⟩,e⟩ := h
  change x.2 = t at ht
  subst t
  obtain ⟨n,h1,h2⟩ := (backward_star _ _).mp hg
  rw [star_iff] at e
  obtain ⟨j,hj⟩ := e
  rw [tensor_rep] at hj
  obtain ⟨h3,h4⟩ := (forward_rep _ _ _).mp hj.1
  dsimp [tot2] at *
  exact ⟨by omega,j,by omega,hj.2⟩

theorem weak_full {p : Action A} {x : Pair × A} {y : A}
    (h : p.bounded (tot2 x.1) x.2 y) :
    ∃ b, weak p x (b,y) ∧ tot2 x.1 = tot2 b := by
  obtain ⟨j,hj,h⟩ := h
  refine ⟨(tot2 x.1 - j,j),⟨((tot2 x.1,0),x.2),⟨?_,rfl⟩,?_⟩,by simp [tot2] at *; omega⟩
  · rw [backward_star]
    exact ⟨x.1.2,rfl,(Nat.zero_add _).symm⟩
  · rw [star_iff]
    refine ⟨j,?_⟩
    rw [tensor_rep]
    exact ⟨(forward_rep _ _ _).mpr ⟨(Nat.sub_add_cancel hj).symm,(Nat.zero_add _).symm⟩,h⟩

def pooled (v : Vec (Unit ⊕ Unit)) := tot2 (read2 v)

theorem bounded_read {ι : Type} {a : Vec ι → A} {p : X → Action A}
    (h : Writes V a p) :
    Writes V (pairRead pooled a) (fun x s t => s.1 = t.1 ∧ (p x).bounded s.1 s.2 t.2) := by
  apply (weak_write h).refine (g := fun z => (tot2 z.1,z.2))
  intro x
  refine ⟨fun _ _ h => weak_sound h,?_⟩
  rintro s ⟨n,y⟩ ⟨hn,hy⟩
  obtain ⟨b,e,hb⟩ := weak_full (x := s) hy
  exact ⟨(b,y),e,Prod.ext (hb.symm.trans hn) rfl⟩

theorem pooled_put : Writes V pooled (fun _ => put 1) := by
  apply (put_one.tensor idle).refine (g := tot2)
  intro x
  constructor
  · rintro ⟨u,v⟩ ⟨a,b⟩ ⟨h,e⟩
    simp only [put,tot2,keep] at *
    omega
  · rintro ⟨u,v⟩ y h
    exact ⟨(u+1,v),⟨rfl,rfl⟩,by simp only [put,tot2] at *; omega⟩

theorem pooled_take : Writes V pooled (fun _ => take 1) := by
  apply ((take_one.tensor idle).alt (idle.tensor take_one)).refine (g := tot2)
  intro x
  constructor
  · rintro ⟨u,v⟩ ⟨a,b⟩ (⟨h,e⟩ | ⟨e,h⟩) <;> simp only [take,tot2,keep] at * <;> omega
  · rintro ⟨u,v⟩ y h
    by_cases hu : 0 < u
    · exact ⟨(u-1,v),.inl ⟨show u = u-1+1 by omega,rfl⟩,by simp only [take,tot2] at *; omega⟩
    · simp only [take,tot2] at h
      exact ⟨(u,v-1),.inr ⟨rfl,show v = v-1+1 by omega⟩,by simp only [tot2]; omega⟩

end VASS
