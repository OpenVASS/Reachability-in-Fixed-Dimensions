import Proofs.Complexity.Streams

/-!
The Thompson compiler has a closed form under descending concatenation.
A chain of j right branches multiplies the address plus one by 4^j.
-/

namespace VASS.Numerical

open Function Program State

variable {X : Type} {k d : ℕ} {V : (X → ℕ) → Prop}

theorem rename_append (f : State → State) (G H : Graph (Fin d)) :
    rename f (G++H) = rename f G ++ rename f H := by simp [rename]

theorem rename_concat (f : State → State) (p : ℕ → Graph (Fin d)) (n : ℕ) :
    rename f (concat p n) = concat (fun i => rename f (p i)) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [concat,rename_append,ih,concat]

theorem rename_succ (n : ℕ) (g : Graph (Fin d)) :
    rename (right^[n+1]) g = rename right (rename (right^[n]) g) := by
  unfold rename
  rw [List.map_map,iterate_succ']
  rfl

theorem number_right (n : ℕ) (v : State) :
    (right^[n] v).number + 1 = 4^n*(v.number+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply',State.number,pow_succ',mul_assoc,← ih];ring

namespace Render

variable {p : X → Graph (Fin d)}

theorem affine (h : Render k d V p) {a b c : X → ℕ}
    (ha : Computes k V a) (hb : Computes k V b) (hc : Computes k V c)
    {r : X → State → State}
    (he : ∀ x v, (r x v).number = a x*(v.number+1)+b x-c x) :
    Render k d V (fun x => rename (r x) (p x)) := by
  induction h with
  | nil => exact .nil
  | @edge X V s t op hs ht =>
    apply Render.edge (a := fun x => r x (s x)) (b := fun x => r x (t x)) op
    · simp only [he]
      exact ((ha.mul (hs.add (.const 1))).add hb).sub hc
    · simp only [he]
      exact ((ha.mul (ht.add (.const 1))).add hb).sub hc
  | append _ _ ih ig =>
    simp only [rename_append]
    exact (ih ha hb hc he).append (ig ha hb hc he)
  | over hn _ ih =>
    simp only [rename_concat]
    exact Render.over hn (ih ha.fst hb.fst hc.fst
      (r := fun x v => r x.1 v) (fun x v => he x.1 v))

theorem left (h : Render k d V p) :
    Render k d V (fun x => rename State.left (p x)) :=
  h.affine (.const 4) (.const 0) (.const 2) (fun _ _ => by rw [State.number];omega)

theorem rights (h : Render k d V p) {n : X → ℕ} (hn : Computes k V n) :
    Render k d V (fun x => rename (right^[n x]) (p x)) := by
  apply h.affine ((Computes.const 4).pow hn) (.const 0) (.const 1)
  intro x v
  rw [← number_right];omega

theorem right (h : Render k d V p) :
    Render k d V (fun x => rename State.right (p x)) := h.rights (.const 1)

end Render

def connectors (i : Fin d) : Graph (Fin d) :=
  link i 0 entry (left entry) ++ link i 1 (left exit) (right entry) ++ link i 2 (right exit) exit

def front (i : Fin d) (p : ℕ → Program (Fin d)) (n j : ℕ) : Graph (Fin d) :=
  rename (right^[j]) (rename left ((p (n-(j+1))).graph i))

def back (i : Fin d) (n j : ℕ) : Graph (Fin d) :=
  rename (right^[n-(j+1)]) (connectors i)

theorem front_succ (i : Fin d) (p : ℕ → Program (Fin d)) (n : ℕ) :
    concat (front i p (n+1)) (n+1) =
      rename left ((p n).graph i) ++ rename right (concat (front i p n) n) := by
  rw [concat_succ,rename_concat]
  have e : (fun j => front i p (n+1) (j+1)) = fun j => rename right (front i p n j) := by
    funext j
    rw [front,front,rename_succ,Nat.succ_sub_succ_eq_sub]
  rw [e]
  simp [front,rename]

theorem back_succ (i : Fin d) (n : ℕ) :
    concat (back i (n+1)) (n+1) =
      rename right (concat (back i n) n) ++ connectors i := by
  rw [rename_concat]
  induction n with
  | zero => simp [concat,back,rename]
  | succ n ih =>
    rw [concat_succ (back i (n+1+1)),concat_succ (fun j => rename right (back i (n+1) j))]
    have h : ∀ n, (fun j => back i (n+1) (j+1)) = back i n := by
      intro n
      funext j
      rw [back,back,Nat.succ_sub_succ_eq_sub]
    rw [h,ih]
    simp only [back,Nat.succ_sub_succ_eq_sub,Nat.sub_zero,← rename_succ,List.append_assoc]

theorem graph_down (i : Fin d) (p : ℕ → Program (Fin d)) (n : ℕ) :
    (Program.down p n).graph i =
      concat (front i p n) n ++ rename (right^[n]) (Program.skip.graph i) ++
        concat (back i n) n := by
  induction n with
  | zero => simp [Program.down,concat,rename]
  | succ n ih =>
    have hs : ∀ u v : Program (Fin d), (u.seq v).graph i =
        rename left (u.graph i) ++ rename right (v.graph i) ++ connectors i := by
      intro u v
      simp only [Program.graph,connectors,List.append_assoc]
    rw [Program.down,hs,ih,front_succ,back_succ,rename_succ]
    simp only [rename_append,connectors,List.append_assoc]

theorem render_down {n : X → ℕ} {p : X × ℕ → Program (Fin d)} {i : Fin d}
    (hn : Computes k V n)
    (hp : Render k d (index V) (fun z => (p z).graph i)) :
    Render k d V (fun x => (Program.down (fun j => p (x,j)) (n x)).graph i) := by
  simp only [graph_down]
  let j (z : X × ℕ) := n z.1 - (z.2+1)
  have hj : Computes k (index V) j := hn.fst.sub (Computes.idx.add (.const 1))
  have hs : ∀ f, index V f → Computes k (index V) (f ∘ (fun z : X × ℕ => (z.1,j z))) := by
    rintro f (rfl | ⟨g,hg,rfl⟩)
    · exact hj
    · exact (Computes.var hg).fst
  have ha := ((hp.subst hs).left).rights Computes.idx
  have hb := (Render.const (k := k) (V := V) (Program.skip.graph i)).rights hn
  have hc := (Render.const (connectors i)).rights hj
  exact ((Render.over hn ha).append hb).append (.over hn hc)

end VASS.Numerical
