module

public import GSH.Late.Continuation

@[expose] public section

/-!
Coordinate agreement for every endpoint on the right, including
the first representative when the close marker lies on the left.
-/
set_option autoImplicit false
namespace GSH.Late
open GSH.High GSH.Scan GSH.Avoider
open GSH.Mix.Period GSH.Mix.Products GSH.Mix.Phases

variable {A M V : Type} {n k i m : Nat} {τ x y t r l u : Int}
    {F : Frame n τ k} {Z : Markers A F} {f g : Line A} {w b : Path}
    {j : Family n} (T : Action A M V)

theorem right_first (late : j.late=true) (hx : F.band j x)
    (run : Track Z f t w) (first : x≤(w (j.h.val+1)).raw) :
    max (w (j.h.val+1)).rep x=
      if (w (j.h.val+1)).bit then x else (w (j.h.val+1)).raw := by
  have fit := margin hx late
  have prev := run.bounds j.h.val (by omega)
  have state := run.step_bounds j.h.isLt
  cases e : (w (j.h.val+1)).bit with
  | true =>
    have := state.2.2.2.2.2.2.2 e
    simp only [↓reduceIte]
    omega
  | false =>
    have := state.2.2.2.2.2.2.1 e
    simp only [Bool.false_eq_true,↓reduceIte]
    omega

def Connected (w b : Path) (x y : Int) (i : Nat) :=
  (w i).bit=(b i).bit ∧ max (w i).rep x+(y-x)=max (b i).rep y

theorem right_all (late : j.late=true) (hx : F.band j x) (hy : F.band j y)
    (run : Track Z f t w) (sim : Track Z g u b)
    (first : x≤(w (j.h.val+1)).raw) (second : y≤(b (j.h.val+1)).raw)
    (caps : EqualCaps F j.h.val t u x y) (same : Aligned f g x y 0 (30*F.N))
    (data : record T j f w x=record T j g b y) :
    ∀ i, i≤n → Connected w b x y i := by
  have start := opening late hx hy run sim first second caps same
  have mx := margin hx late
  have my := margin hy late
  have raw (i : Nat) (lo : j.h.val<i) (hi : i≤n) :
      (w i).raw+(y-x)=(b i).raw := by
    induction i with
    | zero => omega
    | succ i ih =>
      by_cases on : i=j.h.val
      · rw [on]; exact start
      exact (tomorrow hx run sim caps same (i:=i) (by omega) (by omega)
        (ih (by omega) (by omega))).1
  intro i hi
  unfold Connected
  by_cases early : i≤j.h.val
  · have := initial run early
    have := initial sim early
    exact ⟨prefix_bit T data (by omega),by omega⟩
  by_cases now : i=j.h.val+1
  · subst i
    have bit := prefix_bit T data (Nat.le_refl _)
    rw [right_first late hx run first,right_first late hy sim second,bit]
    exact ⟨rfl,by split <;> omega⟩
  have l := later run (j:=j) (by omega) hi
  have r := later sim (j:=j) (by omega) hi
  cases i with
  | zero => omega
  | succ i =>
    obtain ⟨_,rep,bit⟩ := tomorrow hx run sim caps same (i:=i) (by omega) hi
      (raw i (by omega) (by omega))
    exact ⟨bit,by omega⟩

theorem suffix {a b c d : Int}
    (same : Aligned f g x y 0 (30*F.N)) (op : a+(y-x)=b) (cl : c+(y-x)=d)
    (lo : x≤a) (hi : c≤x+30*F.N) :
    block T f a c=block T g b d := by
  have p := displace (f:=f) (u:=g) (x:=x) (y:=y) (r:=30*F.N) (i:=a-x) (j:=c-x)
    same (by omega) (by omega)
  rw [show x+(a-x)=a by omega,show x+(c-x)=c by omega,show y+(a-x)=b by omega,
      show y+(c-x)=d by omega] at p
  exact congrArg T.prod p

end GSH.Late
