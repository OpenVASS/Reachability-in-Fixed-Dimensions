import Proofs.Upper.FreeTape.Rate
import Proofs.Upper.Base.Plain

namespace VASS.Ordinary.Raw.Reward.Layers.Tape

open Journey Finset
variable {d p q k n b t L H M N X Y K : ℕ} {G E w u v c : List (Arc d)}
    {x y z : Config d} {π : Price d} {i j l : Fin d}
    {A B : Tape d} {f g : ℕ → ℕ} {a : Arc d}

open Line

variable {s : ℤ}

def atom (u c v : List (Arc d)) (s : ℤ) (n : ℕ) : Tape d :=
  ⟨1,fun _ => effect (u++c++v),fun _ => effect c,fun _ => s,fun _ => n⟩

theorem read_atom (u c v : List (Arc d)) (s : ℤ) (n b : ℕ) (x y : Config d)
    (U : Stocking d) (f : ℕ → ℕ) (i : Fin d) :
    (atom u c v s n).read U f 1 i = U i +
      Linear.read ((form x y u c v b).column i) (fun _ => f 0) + (form x y u c v b).offset i := by
  simp only [read,atom,fixed,score,form,Linear.read,Fin.sum_univ_one,sum_range_one]
  ring

theorem clip_at {b K X Y : ℕ} (hK : dataSize b ≤ K)
    (hx : min (K : ℤ) X ≤ (Y : ℤ)) : min X (2*b*b) ≤ Y := by
  unfold dataSize at hK;omega

theorem single (hs : shape G x.pc y.pc b u c v) (hv : BoundUpdates G b)
    (hb : dataSize b ≤ K) (hw : Run G x (u ++ copies c (n+1) ++ v) y)
    (hf : ∃ a, Walk (unpaid π G) a c a)
    (ha : (s = -1 ∨ s = 0 ∨ s = 1) ∧ effect c i = (p : ℤ)*s ∧ effect c j = -(q : ℤ)*s) :
    (atom u c v s n).Valid G π i j p q K x y := by
  let J := Journey.mk G (u ++ copies c (n+1) ++ v) x y
  have hl := plain_of (J := J) hs hv hb hw
  have he (l) : (atom u c v s n).read x.stock (atom u c v s n).old 1 l = y.stock l := by
    rw [read_atom _ _ _ _ _ b x y]
    exact ((holds hw b l).2.2).symm
  obtain ⟨a,hf⟩ := hf
  refine ⟨fun _ _ l => hl.size.2.2.1 l,fun _ _ l => hl.size.2.1 l (0 : Fin 1),
    fun _ _ => ⟨a,c,hf,rfl⟩,fun _ _ => ha.1,fun _ _ => ha.2.1,fun _ _ => ha.2.2,
    ?_,he,?_⟩
  · intro k hk l
    change k ≤ 1 at hk
    rcases show k = 0 ∨ k = 1 by omega with rfl|rfl
    · simp
    · rw [he];omega
  intro U V f hs' hy
  have heq : (form x y u c v b).Equations U V (fun _ => f 0) := by
    intro l
    refine ⟨clip_at hb ?_,clip_at hb ?_,?_⟩
    · simpa only [read_start] using hs' 0 (Nat.zero_le _) l
    · have h := hs' _ le_rfl l
      rw [hy] at h
      change min (K : ℤ) ((atom u c v s n).read _ _ 1 l) ≤ _ at h
      rwa [he] at h
    · have h := hy l
      change (atom u c v s n).read _ _ 1 l = _ at h
      rw [read_atom _ _ _ _ _ b x y] at h
      exact h.symm
  obtain ⟨w,hw,_⟩ := hl.restore U V _ (f 0+1) (by omega) heq (fun _ => Nat.le_succ _)
  exact ⟨_,hw⟩

end VASS.Ordinary.Raw.Reward.Layers.Tape
