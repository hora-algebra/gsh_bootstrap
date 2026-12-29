module

public import GSH.Pulse.Result

@[expose] public section

/-!
A left tag is checked on a prefix alone. The possible local readings
of the right side involve no guessed choice of that prefix. The typical
use is to check a condition on every member of the reading set.
-/
set_option autoImplicit false
namespace GSH.Pulse
open GSH.High GSH.Scan GSH.Avoider GSH.Mix.Period
open scoped Classical
noncomputable section
variable {A M V C E H D : Type} {n k i j a m : Nat} {τ t x y o u r : Int}
  {F : High.Frame n τ k} {Z : Markers A F} {f h : Line A} {w b : Path}
  {T : Action A M V} {v : High.Vector M n} {z : Flags n}


structure Core {A M V : Type} (T : Action A M V) (E D C : Type) (n m : Nat) (τ : Int) (k : Nat) where
  J : Physical.Frame A E n τ k
  Z : Markers A J.toFrame
  Y : Physical.Late T Z D
  B : Table T C n
  get : E → Data M D n m
  l : List (Letters M)
  all : ∀ z, z∈l
  len : l.length=m
  seed : D
  ready : Ready B (budget m)

namespace Core
variable (K : Core T E D C n m τ k)
  (R : Rule C V H M n)

def out (f : Line A) (t r : Int) :=
  evalAt K.B R K.J.toFrame f t (track K.Z f t) r

theorem out_product (endAt : (K.J.lev n).M ≤ r) :
    (K.out R f t r).product T=block T f 0 r :=
  product_true K.B R (spec K.Z f t) endAt

theorem out_visible (endAt : (K.J.lev n).M ≤ r) (same : Same 0 r f h) :
    K.out R f t r=K.out R h t r :=
  determined K.B R (spec K.Z f t) (spec K.Z h t) endAt same

def left (j : K.J.Tag) (x : Int) (p : Word A) :=
  K.J.L j x ∧ verify K.Y (K.J.info j).1 (K.get (K.J.info j).2)
      (K.J.cert j) (K.J.offset j) x p

def right (j : K.J.Tag) (h : Line A) (y : Int) :=
  K.J.R j y ∧ fullRows T K.Z K.J.D (K.get (K.J.info j).2).rows h y

def answers (j : K.J.Tag) (h : Line A) (y r : Int) (s : Result C V H M n) :=
  ∃ x f, K.left j x (cut f 0 x) ∧
    Same 0 (30*K.J.N) (shift f x) h ∧ s=K.out R f (x+y) (x+r)

theorem truthful {j : K.J.Tag} (tag : K.left j x (cut f 0 x))
    (both : Same 0 (30*K.J.N) (shift f x) h) (sum : x+y=t) :
    K.answers R j h y r (K.out R f t (x+r)) :=
  ⟨x,f,tag,both,by rw [sum]⟩

def recorded (act : Physical.Info n E → Physical.Info n E → Directed C V H)
    (d : Physical.Pair n E) : Rule C V H M n :=
  match d with
  | some (a,b) => filter a.1 (K.get a.2) (K.get b.2) (act a b)
  | none => fun _ _ => none

theorem allowance (act : Physical.Info n E → Physical.Info n E → Directed C V H)
    (d : Physical.Pair n E) :
    Controlled (K.recorded act d) (m*WideRows.limit m+1) := by
  cases d with
  | none => exact Controlled.empty.mono (by omega)
  | some pair =>
    cases pair with
    | mk l r =>
      obtain ⟨ll,ok,e⟩ : ∃ ll : List (Letters M), (∀ z, z∈ll) ∧ ll.length=m :=
        ⟨K.l,K.all,K.len⟩
      subst m
      exact filter_small ll ok l.1 (K.get l.2) (K.get r.2) (act l r)

theorem crossed
    (act : Physical.Info n E → Physical.Info n E → Directed C V H)
    {j j' : K.J.Tag} (ne : j≠j')
    (west : K.left j x (cut f 0 x)) (east : K.right j' h y)
    (same : Same 0 (30*K.J.N) (shift f x) h)
    (near : Physical.Near K.J.N K.J.D x y t) :
    K.recorded act (K.J.read t) (tape (block T f) (track K.Z f t) n)
        (flags K.J.toFrame t (track K.Z f t)) =
      some (act (K.J.info j) (K.J.info j')) := by
  rw [K.J.cross ne west.1 east.1 near,recorded,filter,ite_eq_left]
  exact real_gate west.2 (K.J.left west.1).1 (K.J.left west.1).2.2
    (spec K.Z f t) east.2 same near

theorem right_same {j : K.J.Tag} (tag : K.right j f y)
    (both : Same 0 (30*K.J.N) f h) : K.right j h y := by
  refine ⟨tag.1,?_⟩
  rintro s v ⟨a,p,c,w,b,sa,al,eq,path,mem,rfl⟩
  exact tag.2 _ _ ⟨a,p,c,w,b,sa,al,eq,path,
    fun i l u => (mem i l u).trans (both i l u).symm,rfl⟩

variable {R} {c : Offer C V} {q : Family n}
abbrev Fits (a : Choice K.Y K.B R K.J.D c f t (track K.Z f t) q m)
    (o : Int) (j : K.J.Tag) :=
  (K.J.info j).1=.ordinary q ∧ K.get (K.J.info j).2=a.data o ∧
  (q.late=true → K.J.cert j=a.cert) ∧ K.J.offset j=o

theorem verify_iff {a : Choice K.Y K.B R K.J.D c f t (track K.Z f t) q m}
    {j : K.J.Tag} (fit : K.Fits a o j) (p : Word A) :
    K.left j x p ↔ K.J.L j x ∧ verify K.Y (.ordinary q) (a.data o) a.cert o x p := by
  rw [left,fit.1,fit.2.1,fit.2.2.2]
  simp only [verify]
  exact and_congr_right fun _ => and_congr_right fun _ =>
    forall_congr' fun e => by rw [fit.2.2.1 e]

theorem usable {a : Choice K.Y K.B R K.J.D c f t (track K.Z f t) q m}
    {j : K.J.Tag} (fit : K.Fits a o j) (west : K.J.L j x)
    (east : K.J.R j y) (sum : x+y=t) :
    K.left j x (cut f 0 x) ∧ ∀ h, Same 0 (30*K.J.N) (shift f x) h →
       K.right j h y ∧
       ∀ r, 10*K.J.N≤r → r≤24*K.J.N →
       ∀ s, K.answers R j h y r s → Compatible T c (K.out R f t (x+r)) s := by
  have range := (K.J.left west).2.2 q fit.1
  rw [fit.2.2.2] at range
  refine ⟨(K.verify_iff fit _).mpr ⟨west,a.left range⟩,?_⟩
  intro h h₀
  have r₀ : K.right j (shift f x) y := by
    rw [right,fit.2.1]
    exact ⟨east,by rw [show y=t-x by omega]; exact a.contain _ _ range⟩
  refine ⟨K.right_same r₀ h₀,?_⟩
  rintro r lo hi _ ⟨x',f',l',s,rfl⟩
  have range' := (K.J.left l'.1).2.2 q fit.1
  rw [fit.2.2.2] at range'
  have cap := K.J.stable west l'.1 east fit.1
  rw [sum] at cap
  exact at_result K.B R (a.safe _ _ _ _ _ _ _ range range' (spec K.Z f' _)
    ((K.verify_iff fit _).mp l').2 cap
    (fun i b e => (h₀ i b e).trans (s i b e).symm) lo hi)

theorem ordinary_choice (clean : Controlled R (budget m))
    (f : Line A) (t : Int) (c : Offer C V) :
    ∃ q, Nonempty (Choice K.Y K.B R K.J.D c f t (track K.Z f t) q m) := by
  obtain ⟨ll,ok,e⟩ : ∃ ll : List (Letters M), (∀ z, z∈ll) ∧ ll.length=m :=
    ⟨K.l,K.all,K.len⟩
  subst m
  exact select K.Y K.seed K.J.D ll ok K.ready clean (spec K.Z f t) c

end Core
end
end GSH.Pulse
