module

public import GSH.Mix.Relative
public import GSH.Mix.Markers

@[expose] public section

/-!
Candidate sorting of §14.3 on an actual delayed angular grid.
The resolving digits are computed before reading any true digit.
Every genuine position in the terminal list survives. 
-/

set_option autoImplicit false
namespace GSH.Mix.Mixed.Line
open GSH.Mix.Period GSH.Mix.Carry GSH.Mix.Distinguish GSH.Mix.Terminal

variable {A : Type} {a : Line} {p r x y c J K q : Int}
  {m n : Nat} {chosen : Int → Prop}

noncomputable def topPart (a : Line) (p : Int) :=
  a.digits (a.t p) (a.m-1)*a.c.w (a.m-1)

noncomputable def center (a : Line) (p : Int) :=
  a.s p-a.topPart p*a.D

def Padding (a : Line) := 0<a.m ∧ 100*a.c.w (a.m-1)≤a.N

theorem centered (pad : a.Padding) (p : Int) :
    0≤a.center p-p ∧ 100*(a.center p-p)<a.P := by
  have value : val a.c (a.digits (a.t p)) (a.m-1)+a.topPart p=a.t p := by
    unfold topPart
    rw [←val,show (a.m-1).succ=a.m by have := pad.1;omega,a.t_val]
  have range := (a.canonical (a.t p)).range (a.m-1) (by omega)
  have bounds := (show Angular.Ordinary (a.c.w (a.m-1))
    (val a.c (a.digits (a.t p)) (a.m-1)) from range).join (a.point p).ok.rem
  change Angular.Ordinary (a.c.w (a.m-1)*a.D)
    (val a.c (a.digits (a.t p)) (a.m-1)*a.D+a.rem p) at bounds
  have scale := Int.mul_le_mul_of_nonneg_right pad.2 (Int.le_of_lt a.pos)
  rw [Int.mul_assoc] at scale
  have atCenter : a.center p-p=val a.c (a.digits (a.t p)) (a.m-1)*a.D+a.rem p := by
    unfold center
    rw [a.anchor_eq]
    have shifted := congrArg (fun z => z*a.D) value
    try dsimp at shifted
    rw [Int.add_mul] at shifted
    omega
  rw [atCenter]
  unfold Angular.Ordinary at bounds
  unfold P
  omega

def NearCenter (a : Line) (center x : Int) :=
  50*(x-center)<a.P ∧ 50*(center-x)<a.P

theorem true_near (pad : a.Padding) (p : Int) : a.NearCenter (a.center p) p := by
  have := centered pad p
  have := a.positive
  unfold NearCenter
  omega

def cutPos (J K x : Int) := x-J-K

def admitted (a : Line) (chosen : Int → Prop) (q phase center J K x : Int) :=
  chosen x ∧ x%q=phase ∧ a.NearCenter center (cutPos J K x)

noncomputable def atCut (a : Line) (J K x : Int) :=
  a.digits (a.t (cutPos J K x))

theorem separate {v center : Int} (pq : 3*a.D<q)
    (f : a.admitted chosen q v center J K x)
    (g : a.admitted chosen q v center J K y) (ne : x≠y) :
    val a.c (a.atCut J K x) a.m≠val a.c (a.atCut J K y) a.m := by
  have loc : ∀ x, a.admitted chosen q v center J K x →
      50*((a.point (cutPos J K x)).pos-center)<a.N*a.D ∧
      50*(center-(a.point (cutPos J K x)).pos)<a.N*a.D :=
    fun _ h => h.2.2
  have frame : ∀ x y, a.admitted chosen q v center J K x →
      a.admitted chosen q v center J K y →
      (a.point (cutPos J K x)).Aligned (a.point (cutPos J K y)) := by
    intro u v' l h
    have A := l.2.2
    have B := h.2.2
    unfold NearCenter at A B
    exact a.aligned (by unfold Line.K H;omega)
  unfold atCut
  rw [a.t_val,a.t_val]
  exact separated (J:=J) (a:=K) pq
    (fun _ _ l h => l.2.1.trans h.2.1.symm) (fun _ _ => rfl) loc frame x y f g ne

theorem sorted {v center : Int} (pq : 3*a.D<q) (bound : Small chosen n) :
    let test := a.admitted chosen q v center J K
    let code := a.atCut J K
    Small (Slot a.m code test) (budget n) ∧
    (∀ read, Small (Passes a.m code test read) 1) ∧
    (∀ x, test x → ∀ read, (∀ i, Slot a.m code test i → read i=code x i) →
      ∀ y, Passes a.m code test read y ↔ y=x) := by
  intro test code
  have split : ∀ x y, test x → test y → x≠y →
      val a.c (code x) a.m≠val a.c (code y) a.m :=
    fun _ _ l h => separate pq l h
  exact ⟨slots _ _ (bound.implies (fun _ h => h.1)),at_most_one split,
    fun _ h _ => true_wins split h⟩

theorem exact_position {f : Int → A} {left : Int → Prop}
    {right : (Int → A) → Int → Int → Prop} {Q d L v : Int}
    (padding : a.Padding) (pq : 3*a.D<q) (large : Q<q) (long : 4*d≤L)
    (choices : Small left m)
    (rhs : ∀ g z, Least z g → Q<z → z≤d → Small (right g z) m)
    (list : Candidate f left right q Q d L r c)
    (placement : c=p+K+J) (phase : c%q=v) :
    let test := a.admitted (Candidate f left right q Q d L r) q v (a.center p) J K
    let code := a.atCut J K
    Small (Slot a.m code test) (budget (3*m+m*m)) ∧
    (∀ read, Small (Passes a.m code test read) 1) ∧
    (∀ read, (∀ i, Slot a.m code test i → read i=a.digits (a.t p) i) →
       ∀ y, Passes a.m code test read y ↔ y=c) := by
  intro test code
  have bound := Terminal.count (f:=f) (r:=r) (by have := a.pos; omega) large long choices rhs
  have enlarged := bound.mono (show m*2+m*m≤3*m+m*m by omega)
  obtain ⟨small,one,exact⟩ := sorted (v:=v) (center:=a.center p) (J:=J) (K:=K) pq enlarged
  have pos : cutPos J K c=p := by unfold cutPos; omega
  have ok : test c := ⟨list,phase,by rw [pos];exact true_near padding p⟩
  refine ⟨small,one,?_⟩
  intro read legal
  exact exact c ok read (fun i h => by rw [atCut,pos];exact legal i h)

/-- The comparison slots are invariant under the actual earlier
translation. The width test translates with the anchor itself. -/
theorem delayed {v center F : Int} (same : a.Translates p F)
    (bound : 0≤center-p ∧ 100*(center-p)<a.P)
    (hx : a.admitted chosen q v center J K x) :
    let y := cutPos (J-F) K x
    a.NearCenter (center+F) y ∧
    a.atCut (J-F) K x=a.atCut J K x ∧
    a.rem y=a.rem (cutPos J K x) := by
  have ppos := a.positive
  have n := hx.2.2
  unfold NearCenter at n
  have phase := same.angle (x:=cutPos J K x) (by unfold H;omega) (by unfold Line.K H;omega)
  have e : cutPos (J-F) K x=cutPos J K x+F := by unfold cutPos;omega
  dsimp
  unfold atCut
  rw [e,phase.1,phase.2.1]
  exact ⟨by unfold NearCenter;omega,rfl,rfl⟩

end GSH.Mix.Mixed.Line
