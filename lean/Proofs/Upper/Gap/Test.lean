import Proofs.Upper.Gap.Combine
import Proofs.Upper.Base.Drop

namespace VASS.Ordinary.Raw.Chain

open Linear

variable {d B T b t k : ℕ} {s r : Chain d} {x y a e : Stocking d} {J : Journey d}

variable {L N M i j : ℕ} {u v : Chain d} {K : Journey d}


namespace Gap

variable {A C D P R U W : ℕ}

variable {c : ℕ}

def Prepared (s : Chain d) (c D T : ℕ) :=
  ∃ g : Finset ℕ, g.card ≤ D*s.size ∧ ∀ B R, 2 ≤ B → D ≤ B → B^D ≤ R →
    Avoids g B R → ∃ A, FitsGap A s c (B^D) R T

def Test (k L c D T : ℕ) (s : Chain d) :=
  let N := (T+1)*D
  Prepared s c D T ∨ ∃ r, Drop k r s ∧ Ready (L+N) r ∧ r.size ≤ s.size+2*N

theorem power (hd : 0 < D) (hb : D ≤ B) : D ≤ B^D := by
  have h := Nat.pow_le_pow_right (hd.trans_le hb) (show 1 ≤ D from hd)
  rw [pow_one] at h
  exact hb.trans h

theorem from_valid {H : Model d} (h : H.Valid s M T) (hm : M ≤ D) (hd : 0 < D) :
    Test k L c D T s := by
  refine .inl ⟨∅,by simp,fun _ _ _ hb _ _ => ⟨_,of_valid h (hm.trans (power hd hb))⟩⟩

theorem from_ports {H : Model d} (h : H.Ports J P R (elementary c R)) (hp : P ≤ M) :
    FitsGap H (visit J) c M R T := by
  exact of_ports ⟨h.cols.trans (Nat.mul_le_mul_left _ hp),
    h.rows.trans (Nat.mul_le_mul_left _ hp),fun j i => (h.coeff j i).trans (exp_mono hp),
    fun j => (h.rhs j).trans (exp_mono (Nat.add_le_add_left hp R)),h.start,h.finish,h.restore⟩

theorem Prepared.join (h : Prepared s c D T) (h' : Prepared r c D T)
    (he : s.last = r.first) : Prepared (s.join r) c D T := by
  classical
  obtain ⟨f,hf,h⟩ := h
  obtain ⟨g,hg,h'⟩ := h'
  refine ⟨f ∪ g,?_,?_⟩
  · rw [size,mul_add]
    exact (Finset.card_union_le ..).trans (Nat.add_le_add hf hg)
  intro B R hb hd hr ha
  obtain ⟨A,hA⟩ := h B R hb hd hr (fun n hn => ha n (Finset.mem_union_left g hn))
  obtain ⟨F,hF⟩ := h' B R hb hd hr (fun n hn => ha n (Finset.mem_union_right f hn))
  exact ⟨_,combine hA hF he⟩

theorem Test.join (h : Ready L (s.join r)) (u : Test k L c D T s)
    (v : Test k L c D T r) : Test k L c D T (s.join r) := by
  obtain ⟨he,hs,hr⟩ := h
  let N := (T+1)*D
  have hl := Nat.le_add_right L N
  rcases u with hu | ⟨a,ha,hg,hm⟩
  · rcases v with hv | ⟨a,ha,hg,hm⟩
    · exact .inl (hu.join hv he)
    · refine .inr ⟨_,ha.right s,⟨he.trans ha.first.symm,hs.mono hl,hg⟩,?_⟩
      rw [size,size];omega
  · refine .inr ⟨_,ha.left r,⟨ha.last.trans he,hg,hr.mono hl⟩,?_⟩
    rw [size,size];omega

end Gap
end VASS.Ordinary.Raw.Chain
