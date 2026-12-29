module

public import GSH.Avoider.Targets

@[expose] public section

/-!
Literal windows. The infinite extension by artificial sites starts
one spacing beyond the end. It uses no new letters. On a chart we
can multiply across any intermediate position, even beyond the end.
-/
set_option autoImplicit false
namespace GSH.Avoider
open scoped Classical
noncomputable section
variable {α M V : Type} {d : Scale} {A : Lang α} {D : Reader α M V}
  {T : Action α M V} {w u v : Word α} {a b c p q x y : Nat}

def Hereditary (A : Lang α) := ∀ u v, A (u++v) → A u ∧ A v

namespace Hereditary
variable (h : Hereditary A)
include h

theorem take (hw : A w) (i : Nat) : A (w.take i) :=
  (h _ (w.drop i) (by rwa [List.take_append_drop])).1

theorem drop (hw : A w) (i : Nat) : A (w.drop i) :=
  (h (w.take i) _ (by rwa [List.take_append_drop])).2

theorem part (hw : A w) (a b : Nat) : A (GSH.Avoider.part w a b) :=
  h.take (h.drop hw a) _
end Hereditary

namespace part
theorem append (w : Word α) (one : a≤b) (two : b≤c) :
    part w a c=part w a b++part w b c := by
  unfold part
  rw [show c-a=b-a+(c-b) by omega,List.take_add,List.drop_drop,Nat.add_sub_of_le one]

theorem pre (w : Word α) (i : Nat) : part w 0 i=w.take i := by simp [part]

theorem post (w : Word α) (i : Nat) : part w i w.length=w.drop i := by
  unfold part
  exact List.take_of_length_le (by simp)

theorem same (w : Word α) (i : Nat) : part w i i=[] := by simp [part]

theorem all (w : Word α) : part w 0 w.length=w := by simp [part]

theorem shift (w : Word α) (i a b : Nat) :
    part (w.drop i) a b=part w (a+i) (b+i) := by
  simp only [part,List.drop_drop,Nat.add_sub_add_right,Nat.add_comm i a]

theorem take (w : Word α) (endAt : b≤c) :
    part (w.take c) a b=part w a b := by
  unfold part
  rw [List.drop_take,List.take_take,Nat.min_eq_left (by omega)]

theorem take_append (u v : Word α) (endAt : b≤u.length) :
    part (u++v) a b=part u a b := by
  rw [←take (u++v) endAt,List.take_append_of_le_length (Nat.le_refl _),List.take_length]
end part

namespace Chart
variable (C : Chart d M V)

def origin := first (fun p => 10*d.R≤p ∧ C.site p)

def Laws (T : Action α M V) :=
  ∀ a b c, a≤b → b≤c → C.product a c=T.mul (C.product a b) (C.product b c)

def Honest (toPos : Nat) :=
  ∀ p, C.site p → p<toPos → (C.signal p).prefixProduct=C.product p (C.endAt p)

theorem Valid.origin_ok {C : Chart d M V} (ok : C.Valid) :
    C.site C.origin ∧ 10*d.R≤C.origin ∧ C.origin≤10*d.R+3*d.gap := by
  obtain ⟨p,site,lo,hi⟩ := ok.dense (10*d.R)
  have good := first_ok (P:=fun p => 10*d.R≤p ∧ C.site p) ⟨_,lo,site⟩
  exact ⟨good.1.2,good.1.1,Nat.le_trans (good.2 _ ⟨lo,site⟩) hi⟩
end Chart

namespace Reader
variable (D : Reader α M V) (T : Action α M V) (d : Scale)

def tailSite (d : Scale) (n p : Nat) := ∃ k : Nat, p=n+(k+1)*d.g

def line (w : Word α) : Chart d M V where
  site p := D.site d w p ∨ tailSite d w.length p
  theta := D.theta d w
  signal := D.sig d w
  product i j := T.prod (part w i j)

theorem laws (w : Word α) : (D.line T d w).Laws T := by
  intro a b c one two
  change T.prod (part w a c)=T.mul (T.prod (part w a b)) (T.prod (part w b c))
  rw [part.append w one two,T.append]

variable {T d D}
theorem tailPast {n : Nat} (h : tailSite d n p) : n+d.g≤p := by
  obtain ⟨k,rfl⟩ := h
  rw [Nat.succ_mul k]
  omega

theorem live (known : p≤w.length) :
    (D.line T d w).site p ↔ D.site d w p := by
  constructor
  · rintro (h|h)
    · exact h
    have := tailPast h
    have := d.g_pos
    omega
  exact Or.inl

theorem head (h : (D.line T d w).site p) (known : p≤w.length) :
    D.site d w p := (live known).mp h

theorem lineTake (pEnd : p≤q) (known : q≤w.length) :
    (D.line T d (w.take q)).site p ↔ (D.line T d w).site p := by
  have bound : p≤(w.take q).length := by rw [List.length_take]; omega
  rw [live bound,live (by omega),site,site,List.take_take,Nat.min_eq_left pEnd]
  simp only [bound,Nat.le_trans pEnd known,true_and]

theorem lineDrop (w : Word α) (past : d.R≤p) (known : x≤w.length) :
    (D.line T d (w.drop x)).site p ↔ (D.line T d w).site (p+x) := by
  have eq : (p+x)-d.R=x+(p-d.R) := by omega
  change (D.site d (w.drop x) p ∨ _) ↔ (D.site d w (p+x) ∨ _)
  apply or_congr
  · unfold site
    rw [List.take_drop,List.length_drop,Nat.add_comm x p,List.drop_drop,←eq]
    exact and_congr (by omega) Iff.rfl
  · simp only [tailSite,List.length_drop]
    exact exists_congr fun k => by omega

theorem thetaDrop (D : Reader α M V) (d : Scale) (w : Word α) (x p : Nat) :
    D.theta d (w.drop x) p+x=D.theta d w (p+x) := by
  unfold theta
  rw [List.drop_drop,Nat.add_comm x p]
  omega

theorem sigDrop (D : Reader α M V) (d : Scale) (w : Word α) (x p : Nat) :
    D.sig d (w.drop x) p=D.sig d w (p+x) := by
  unfold sig
  rw [List.drop_drop,Nat.add_comm x p]

theorem dataTake (D : Reader α M V) (w : Word α) (room : p+3*d.gap≤q) :
    D.theta d (w.take q) p=D.theta d w p ∧ D.sig d (w.take q) p=D.sig d w p := by
  unfold theta sig
  rw [List.drop_take,List.take_take,Nat.min_eq_left (by omega)]
  exact ⟨rfl,rfl⟩

theorem artificial (d : Scale) (n i : Nat) (late : n<i+d.gap) :
    ∃ p, tailSite d n p ∧ i≤p ∧ p≤i+2*d.gap := by
  let ok := fun k => i≤n+(k+1)*d.g
  have ex : ok i := by
    have := Nat.le_mul_of_pos_right (i+1) d.g_pos
    unfold ok
    omega
  obtain ⟨k,hit,minimal⟩ := least_exists (P:=ok) ⟨_,ex⟩
  refine ⟨_,⟨k,rfl⟩,hit,?_⟩
  have := d.source
  cases k with
  | zero => simp only [Nat.zero_add,Nat.one_mul]; omega
  | succ k =>
    have no : ¬ok k := fun yes => Nat.not_succ_le_self _ (minimal _ yes)
    unfold ok at no
    rw [Nat.succ_mul (k+1)]
    omega

theorem artificial_space {m : Nat} (x : tailSite d m a) (y : tailSite d m b)
    (lt : a<b) : a+d.g≤b := by
  obtain ⟨i,rfl⟩ := x
  obtain ⟨j,rfl⟩ := y
  have step : i+1+1≤j+1 := by
    by_cases h : i<j
    · omega
    have := Nat.mul_le_mul_right d.g (show j+1≤i+1 by omega)
    omega
  have upper := Nat.mul_le_mul_right d.g step
  rw [Nat.succ_mul (i+1)] at upper
  omega
end Reader

namespace Inputs
variable (inp : Inputs A T d D)
include inp

theorem valid (hw : A w) : (D.line T d w).Valid := by
  constructor
  · rintro p q (a|a) (b|b) lt
    · exact inp.spaced w hw p q a b lt
    · have := Reader.tailPast b
      have := a.1
      omega
    · have := Reader.tailPast a
      have := b.1
      omega
    · exact Reader.artificial_space a b lt
  · intro i
    by_cases early : i+d.gap≤w.length
    · obtain ⟨p,site,lo,hi⟩ := inp.dense _ hw _ early
      exact ⟨p,Or.inl site,lo,by omega⟩
    obtain ⟨p,site,lo,hi⟩ := Reader.artificial d w.length i (by omega)
    exact ⟨p,Or.inr site,lo,by omega⟩
  · intro p _
    change p≤D.theta d w p ∧ D.theta d w p≤p+2*d.H
    have := inp.bound ((w.drop p).take (3*d.gap))
    unfold Reader.theta
    omega

theorem honest (hw : A w) (room : p+4*d.gap≤w.length) :
    (D.line T d w).Honest p := by
  intro x site early
  exact inp.product _ hw x (Reader.head site (by omega)) (by omega)
end Inputs
end
end GSH.Avoider
