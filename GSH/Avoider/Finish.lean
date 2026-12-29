module

public import GSH.Avoider.Receiver

@[expose] public section

/-!
Terminal computation (including artificial extensions beyond a
short word) and affine dependence on the initial value. The guard
ensuring strict progress makes the definition total even outside
the claimed domain.
-/
set_option autoImplicit false
namespace GSH.Avoider
open scoped Classical
noncomputable section
variable {α M V : Type} {d : Scale} {A : Lang α} {D : Reader α M V}
  {T : Action α M V} {w u v : Word α} {c t l b z n : Nat}
  {C F : Chart d M V} {S P Q : Probe V}

abbrev Entry (V : Type) := V ⊕ Probe V

def Probe.adjust (P : Probe V) (T : Action α M V) (v : V) : Probe V :=
  ⟨P.pos,P.seen,T.plus v P.x⟩

namespace Chart
variable (C : Chart d M V) (T : Action α M V)

def enter : Entry V → Probe V
  | .inl x => ⟨C.origin,History.blank,T.act x (C.product 0 C.origin)⟩
  | .inr r => r

def finish (n : Nat) (P : Probe V) : V :=
  if P.pos+d.L≤n ∧ P.pos<(C.leap T P).pos then
    finish n (C.leap T P)
  else T.act P.x (C.product P.pos n)
termination_by n-P.pos
decreasing_by have := d.localData; omega

theorem enter_x (x : V) :
    C.enter T (.inl x)=(C.enter T (.inl T.zero)).adjust T (T.act x (C.product 0 C.origin)) := by
  unfold enter Probe.adjust
  simp only [←T.distrib,T.origin]

theorem pay_adjust (P : Probe V) (v : V) (q : Nat) :
    C.pay T (P.adjust T v) q=
      (C.pay T P q).adjust T (T.act v (C.cargo T P.pos q)) := by
  unfold pay send Probe.adjust
  simp only [T.distrib,T.assoc]
  rfl

theorem regular_adjust (P : Probe V) (v : V) :
    C.regular T (P.adjust T v)=
      (C.regular T P).adjust T (T.act v (C.cargo T P.pos (C.regular T P).pos)) := by
  unfold regular send Probe.adjust
  simp only [T.distrib]
  rfl

theorem leap_adjust (P : Probe V) (v : V) :
    C.leap T (P.adjust T v)=
      (C.leap T P).adjust T (T.act v (C.cargo T P.pos (C.leap T P).pos)) := by
  rcases C.alternatives T P with ⟨q,hit,eq⟩|⟨none,eq⟩
  · rw [eq,C.paid T (P:=P.adjust T v) hit]
    exact C.pay_adjust T P v _
  rw [eq,C.usual T (P:=P.adjust T v) none]
  exact C.regular_adjust T P v

theorem halt (late : n<P.pos+d.L) : C.finish T n P=T.act P.x (C.product P.pos n) := by
  rw [finish,ite_eq_right (by omega)]

namespace Valid
variable {C T} (ok : C.Valid)
include ok

theorem continue_at (site : C.site P.pos) (room : P.pos+d.L≤n) :
    C.finish T n P=C.finish T n (C.leap T P) := by
  rw [finish,ite_eq_left ⟨room,ok.advances T site⟩]

theorem pass (site : C.site P.pos) (path : C.Reach T P Q)
    (room : Q.pos+d.L≤n) : C.finish T n P=C.finish T n Q := by
  induction path with
  | same => rfl
  | more h ih =>
    have := ok.ordered_reach site (.more h)
    rw [ok.continue_at site (by omega)]
    exact ih (ok.leap_site T site) room

theorem affine (laws : C.Laws T)
    (honest : ∀ p, p+d.L≤n → C.Honest (p+1))
    {P : Probe V} (site : C.site P.pos) (v : V) :
    C.finish T n (P.adjust T v)=
      T.plus (T.act v (C.product P.pos n)) (C.finish T n P) := by
  by_cases interior : P.pos+d.L≤n
  · have move := ok.advances T site
    have budget := ok.bounded T site
    have next := ok.leap_site T site
    have actual := ok.literal (honest _ interior) laws site next move (by omega)
    have eq := affine laws honest next (T.act v (C.cargo T P.pos (C.leap T P).pos))
    rw [ok.continue_at (P:=P.adjust T v) site interior,ok.continue_at site interior,
      C.leap_adjust,eq,actual,T.action,
      ←laws _ _ _ (Nat.le_of_lt move) (by omega)]
  rw [C.halt T (P:=P.adjust T v) (by change n<P.pos+d.L; omega),C.halt T (by omega)]
  exact T.distrib _ _ _
termination_by n-P.pos
decreasing_by have := d.localData; omega

end Valid

namespace Link
variable {C T} (view : Link C F t b l z)
include view

theorem terminal (far : n+d.L≤z) {P : Probe V}
    (site : C.site P.pos) (start : l≤P.pos) (room : P.pos≤n) :
    C.finish T n P=F.finish T (n+t) (P.offset t) := by
  have seen : F.site (P.offset t).pos := (view.sites _ start (by omega)).mp site
  by_cases early : P.pos+d.L≤n
  · have step := view.small.advances T site
    have ins := view.small.bounded T site
    have := d.localData
    have joint := view.ordinary site start (by omega)
    have eq := view.leap T joint (by omega) (by change P.pos+t+_≤_; omega)
    rw [view.small.continue_at site early,view.full.continue_at seen
      (by change P.pos+t+_≤_; omega),←eq]
    exact terminal far (view.small.leap_site T site) (by omega) (by omega)
  rw [C.halt T (by omega),F.halt T (by change n+t<P.pos+t+_; omega)]
  have := view.observed
  rw [view.products _ _ (by omega) room (by omega)]
  rfl
termination_by n-P.pos
decreasing_by omega

end Link
end Chart

namespace Reader
def value (D : Reader α M V) (T : Action α M V) (d : Scale) (i : Entry V) (w : Word α) :=
  let C := D.line T d w
  C.finish T w.length (C.enter T i)

theorem whole (T : Action α M V) (w : Word α) (p : Nat) :
    T.mul (T.prod (part w 0 p)) (T.prod (part w p w.length))=T.prod w := by
  rw [part.pre,part.post,←T.append,List.take_append_drop]
end Reader

namespace Inputs
variable (inp : Inputs A T d D)
include inp

theorem affine (hw : A w) (x : V) :
    D.value T d (.inl x) w=T.plus (T.act x (T.prod w)) (D.value T d (.inl T.zero) w) := by
  have ok := inp.valid hw
  have hon : ∀ p, p+d.L≤w.length → (D.line T d w).Honest (p+1) :=
    fun p room => inp.honest hw (by have := d.localData; omega)
  unfold Reader.value
  dsimp only
  rw [Chart.enter_x,ok.affine (D.laws T d w) hon
    (P:=(D.line T d w).enter T (.inl T.zero)) ok.origin_ok.1,T.action]
  exact congrArg (fun z => T.plus (T.act x z) _) (Reader.whole T w (D.line T d w).origin)

theorem suffix (her : Hereditary A) (hw : A w) (cut : c≤w.length)
    (site : (D.line T d (w.drop c)).site P.pos) (start : d.R≤P.pos)
    (room : P.pos≤(w.drop c).length) :
    (D.line T d w).finish T w.length (P.offset c)=
      D.value T d (.inr P) (w.drop c) := by
  have short := inp.valid (her.drop hw c)
  obtain ⟨z,pt,far,_⟩ := short.dense ((w.drop c).length+d.L)
  have view : Chart.Link (D.line T d (w.drop c)) (D.line T d w) c 0 d.R z := by
    refine ⟨short,inp.valid hw,Nat.zero_le _,pt,?_,?_,?_,?_⟩
    · exact fun _ lo _ => Reader.lineDrop _ lo cut
    · exact fun x _ _ _ => D.thetaDrop d w c x
    · exact fun x _ _ _ => D.sigDrop d w c x
    exact fun a b _ _ _ => congrArg T.prod (part.shift w c a b)
  have eq := view.terminal (T:=T) far site start room
  rw [List.length_drop,Nat.sub_add_cancel cut] at eq
  rw [Reader.value]
  dsimp only [Chart.enter]
  rw [List.length_drop]
  exact eq.symm
end Inputs
end
end GSH.Avoider
