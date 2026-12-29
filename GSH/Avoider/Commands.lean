module

public import GSH.Avoider.Words
public import GSH.Counting

@[expose] public section

/-!
The test C against the history of 120 forecasts, the deterministic
default updates, and the formula for payments by a successful packet.
-/
set_option autoImplicit false
namespace GSH.Avoider
open scoped Classical
noncomputable section
variable {α M V : Type} {d : Scale}

namespace History
def blank : History := fun _ _ => none

def misses (A : History) (u : Color) := ∀ i, ¬(A i).has u

theorem avoid (A : History) : ∃ u, A.misses u := by
  let list := (Count.pairs (List.finRange 120) (List.finRange 120)).map
    (fun x => A x.1 x.2)
  let full := (List.finRange 14401).map some
  by_cases success : ∃ u, A.misses u
  · exact success
  have cover : ∀ i ∈ full, i ∈ list := by
    intro i hi
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hi
    by_cases h : some u ∈ list
    · exact h
    apply False.elim
    apply success
    refine ⟨u,?_⟩
    rintro x ⟨y,eq⟩
    exact h (List.mem_map.mpr ⟨(x,y),Count.pairs_mem.mpr ⟨Count.fin_mem _,Count.fin_mem _⟩,eq⟩)
  have nd : full.Nodup := Count.nd_map (fun _ _ => Option.some.inj) (Count.fin_nd 14401)
  have := Count.nodup_le nd cover
  simp only [full,list,List.length_map,Count.pairs_len,List.length_finRange] at this
  omega

def push (A : History) (W : Forecast) : History := fun i =>
  if i.val=0 then W else A ⟨i.val-1,by omega⟩

theorem now (A : History) (W : Forecast) : A.push W 0=W := by
  unfold push; simp

theorem prior (A : History) (W : Forecast) {i : Nat} (h : i+1<120) :
    A.push W ⟨i+1,h⟩=A ⟨i,by omega⟩ := by
  simp [push]
end History

structure Probe (V : Type) where
  pos : Nat
  seen : History
  x : V

namespace Probe
def offset (p : Probe V) (t : Nat) : Probe V := ⟨p.pos+t,p.seen,p.x⟩

theorem ext {p q : Probe V} (atPos : p.pos=q.pos) (saved : p.seen=q.seen)
    (scalar : p.x=q.x) : p=q := by
  cases p
  cases q
  simp_all

@[simp] theorem zero (p : Probe V) : p.offset 0=p := by
  cases p; rfl

theorem offset_eq {p q : Probe V} {t : Nat} (h : p.offset t=q.offset t) : p=q :=
  ext (Nat.add_right_cancel (congrArg pos h)) (congrArg seen (a₁:=p.offset t) (a₂:=q.offset t) h) (congrArg x (a₁:=p.offset t) (a₂:=q.offset t) h)
end Probe

namespace Chart
variable (C : Chart d M V) (T : Action α M V) {P Q : Probe V} {k n a b q : Nat}

def instruction (P : Probe V) := (C.signal P.pos).cmd
def gate (P : Probe V) := P.seen.misses (C.instruction P).u
def jump (P : Probe V) (q : Nat) :=
  C.gate P ∧ C.aim (C.theta P.pos) (C.instruction P).packet q ∧
    C.covered (C.theta P.pos) (C.bit P.pos) (C.instruction P).W q

theorem only (h : C.jump P a) (k : C.jump P b) : a=b :=
  C.aim_unique h.2.1 k.2.1

def cargo (p q : Nat) : M :=
  T.mul (C.signal p).prefixProduct (C.product (C.endAt p) q)

def send (P : Probe V) (q : Nat) := T.act P.x (C.cargo T P.pos q)

def pay (P : Probe V) (q : Nat) : Probe V :=
  ⟨q,(C.instruction P).packet.give,
    T.plus (C.send T P q) ((C.signal P.pos).beta (C.product (C.endAt P.pos) q))⟩

def regular (P : Probe V) : Probe V :=
  ⟨C.next P.pos,P.seen.push (C.instruction P).W,C.send T P (C.next P.pos)⟩

def walk (P : Probe V) : Nat → Probe V
  | 0 => P
  | n+1 => C.regular T (walk P n)

theorem walk_add (P : Probe V) (a b : Nat) :
    C.walk T P (a+b)=C.walk T (C.walk T P a) b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [←Nat.add_assoc,walk,ih]
    rfl

theorem walk_zero (P : Probe V) : C.walk T P 0=P := rfl

theorem walk_pos (P : Probe V) (n : Nat) : (C.walk T P n).pos=C.orbit P.pos n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [walk,regular,ih,orbit]

theorem recent (P : Probe V) (n : Nat) (h : n<120) :
    (C.walk T P (n+1)).seen ⟨n,h⟩=(C.instruction P).W := by
  induction n with
  | zero => exact History.now P.seen (C.instruction P).W
  | succ n ih =>
    change ((C.walk T P (n+1)).seen.push (C.instruction (C.walk T P (n+1))).W ⟨n+1,h⟩)=(C.instruction P).W
    rw [History.prior _ _ h]
    exact ih (by omega)

theorem stored (P : Probe V) (lt : a<b) (window : b≤a+120) :
    ∃ i, (C.walk T P b).seen i=(C.instruction (C.walk T P a)).W := by
  have := C.recent T (C.walk T P a) (b-a-1) (by omega)
  rw [←C.walk_add,show a+(b-a-1+1)=b by omega] at this
  exact ⟨_,this⟩

theorem excluded (P : Probe V) (lt : a<b) (window : b≤a+120)
    (inW : (C.instruction (C.walk T P a)).W.has (C.instruction (C.walk T P b)).u) :
    ¬C.gate (C.walk T P b) := by
  obtain ⟨i,stored⟩ := C.stored T P lt window
  intro yes
  exact yes i (by rwa [stored])

theorem forecasts_iff :
    C.covered (C.theta P.pos) (C.bit P.pos) (C.instruction P).W q ↔
    ∀ n, 0<n → (C.walk T P n).pos<q →
      (C.instruction P).W.has (C.instruction (C.walk T P n)).u := by
  rw [C.covered_at]
  simp only [walk_pos,instruction]

theorem through (P : Probe V) (h : C.jump (C.walk T P a) q)
    (after : a<b) (early : (C.walk T P b).pos<q) :
    (C.instruction (C.walk T P a)).W.has (C.instruction (C.walk T P b)).u := by
  have eq : C.walk T (C.walk T P a) (b-a)=C.walk T P b := by
    rw [←C.walk_add,Nat.add_sub_of_le (Nat.le_of_lt after)]
  have ok := (C.forecasts_iff T).mp h.2.2 (b-a) (by omega) (by rwa [eq])
  rwa [eq] at ok

theorem direct_pay {l r : Claim M V} (h : Direct T l r (C.signal P.pos))
    (eq : P.x=l.x) (q : Nat) :
    C.pay T P q=⟨q,r.want.packet.give,r.y⟩ := by
  refine Probe.ext rfl ?_ ?_
  · change (C.signal P.pos).cmd.packet.give=_
    rw [h.1]
  change T.plus (C.send T P q) _=r.y
  unfold send cargo
  rw [eq]
  exact h.2 _

namespace Valid
variable {C} (ok : C.Valid)
include ok

theorem walk_site (site : C.site P.pos) (n : Nat) : C.site (C.walk T P n).pos := by
  rw [C.walk_pos]
  exact ok.point site _

theorem walk_order (site : C.site P.pos) (lt : a≤b) :
    (C.walk T P a).pos≤(C.walk T P b).pos := by
  rw [C.walk_pos,C.walk_pos]
  exact ok.ordered site lt

theorem walk_strict (site : C.site P.pos) (lt : a<b) :
    (C.walk T P a).pos<(C.walk T P b).pos := by
  rw [C.walk_pos,C.walk_pos]
  exact ok.strict site lt

theorem walking (site : C.site P.pos) (n : Nat) : P.pos+n≤(C.walk T P n).pos := by
  rw [C.walk_pos]
  exact ok.progresses site n

theorem jumping (site : C.site P.pos) (h : C.jump P q) :
    C.site q ∧ C.cost P.pos+99*d.G<C.cost q ∧ C.cost q<C.cost P.pos+112*d.G ∧
      P.pos+d.G≤q ∧ q<P.pos+d.L/10 :=
  ok.aimed (ok.tick _ site).1 (ok.tick _ site).2 h.2.1

theorem within (site : C.site P.pos) (h : C.jump (C.walk T P a) q)
    (after : a≤b) (early : (C.walk T P b).pos<q) : b≤a+112 := by
  have hq := (ok.jumping (ok.walk_site T site a) h).2.2.1
  have ord : C.orbit (C.walk T P a).pos (b-a)<q := by
    rw [←C.walk_pos T,←C.walk_add,Nat.add_sub_of_le after]
    exact early
  have := ok.few (ok.walk_site T site _) ord (Nat.le_of_lt hq)
  omega

theorem conflict (site : C.site P.pos) (h : C.jump (C.walk T P a) q)
    (after : a<b) (early : (C.walk T P b).pos<q) :
    ¬C.gate (C.walk T P b) :=
  C.excluded T P after (by have := ok.within T site h (Nat.le_of_lt after) early; omega)
    (C.through T P h after early)

theorem no_competition (site : C.site P.pos) (h : C.jump (C.walk T P a) q)
    (after : a<b) (g : C.gate (C.walk T P b)) : q≤(C.walk T P b).pos := by
  apply Nat.le_of_not_gt
  intro early
  exact ok.conflict T site h after early g
end Valid
end Chart
end
end GSH.Avoider
