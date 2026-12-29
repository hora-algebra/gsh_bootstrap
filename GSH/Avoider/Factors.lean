module

public import GSH.Avoider.Finish
public import GSH.Factors

@[expose] public section

/-!
The literal finite-factor predicates. Every noninitial factor
tests its receiving record on a fixed window of that same factor.
This keeps the receiving test intact when the next outgoing cut
is chosen. The sender uses a chart truncated at the proposed site
and the literal trial letters after that site.
-/
set_option autoImplicit false
namespace GSH.Avoider
open scoped Classical
noncomputable section
variable {α M V : Type} {d : Scale} {A : Lang α} {D : Reader α M V}
  {T : Action α M V} {w u v : Word α} {c z : Nat}
  {C F : Chart d M V} {J P Q : Probe V} {i : Entry V}
  {x y : V} {h : Claim M V}

namespace Reader
variable (D : Reader α M V) (T : Action α M V) (d : Scale)

def incoming : Entry V → Lang α
  | .inl _, _ => True
  | .inr Q, w => D.receive T d Q w

def sender (i : Entry V) (u : Word α) :=
  1000*d.L≤u.length ∧ u.length≤2000*d.L ∧ D.incoming T d i u ∧
    ∃ J h, D.site d u J.pos ∧ u.length≤J.pos+d.H ∧
      (D.line T d (u.take J.pos)).dispatch T
        ((D.line T d (u.take J.pos)).enter T i) J h ∧
      D.left (part u J.pos u.length) h

def terminal : Entry V → V → Lang α
  | .inl x, y, w => w.length≤5000*d.L ∧ D.value T d (.inl x) w=y
  | .inr Q, y, w => 1000*d.L≤w.length ∧ w.length≤3000*d.L ∧
      D.receive T d Q w ∧ D.value T d (.inr Q) w=y

def system : System α V (Probe V) where
  send := D.sender T d
  finish := D.terminal T d
  pad := fun _ => False
  value := D.value T d

theorem bounded : (D.system T d).Bounded (5000*d.L) where
  send := fun _ _ h => by change D.sender T d _ _ at h; have := h.2.1; omega
  finish := by
    rintro (x|r) y w h
    · exact h.1
    change D.terminal T d (.inr r) y w at h
    have := h.2.1
    omega
  pad := fun _ h => False.elim h

variable {D T d}
theorem incoming_append (enough : 1000*d.L≤u.length) :
    D.incoming T d i (u++v) ↔ D.incoming T d i u := by
  cases i with
  | inl => exact Iff.rfl
  | inr => exact receive_append enough

theorem incoming_take (enough : 1000*d.L≤c) :
    D.incoming T d i (w.take c) ↔ D.incoming T d i w := by
  cases i with
  | inl => exact Iff.rfl
  | inr => exact receive_same (window_take enough)

theorem received (beginning : (D.system T d).begins Q w) :
    1000*d.L≤w.length ∧ D.receive T d Q w := by
  rcases beginning with ⟨_,last⟩|⟨u,v,first,rfl⟩
  · exact ⟨last.1,last.2.2.1⟩
  have room : 1000*d.L≤u.length := first.1
  exact ⟨by rw [List.length_append]; omega,(receive_append room).mpr first.2.2.1⟩

theorem finished (last : D.terminal T d i y w) : D.value T d i w=y := by
  cases i with
  | inl => exact last.2
  | inr => exact last.2.2.2

theorem emptyPads (pads : Iter (D.system T d).pad w) : w=[] := by
  cases pads with
  | nil => rfl
  | cons impossible _ => exact False.elim impossible
end Reader

namespace Chart.Link
variable (view : Link C F 0 0 0 z)
include view

theorem sameOrigin (large : 10*d.R+3*d.gap≤z) : C.origin=F.origin := by
  obtain ⟨pt,lo,hi⟩ := view.small.origin_ok
  obtain ⟨ft,l,h⟩ := view.full.origin_ok
  exact Nat.le_antisymm
    (first_le (P:=fun p => 10*d.R≤p ∧ C.site p)
      ⟨l,(view.sites F.origin (Nat.zero_le _) (by omega)).mpr ft⟩)
    (first_le (P:=fun p => 10*d.R≤p ∧ F.site p)
      ⟨lo,(view.sites C.origin (Nat.zero_le _) (by omega)).mp pt⟩)

theorem sameEntry (large : 10*d.R+3*d.gap≤z) : C.enter T i=F.enter T i := by
  cases i with
  | inr => rfl
  | inl x =>
    have := view.small.origin_ok
    have prod := view.products 0 C.origin (Nat.zero_le _) (Nat.zero_le _) (by omega)
    simp only [Nat.add_zero] at prod
    rw [Chart.enter,Chart.enter,prod,view.sameOrigin large]
end Chart.Link

namespace Inputs
variable (inp : Inputs A T d D)
include inp

theorem initial (hw : A w) (room : 1000*d.L≤w.length) (licensed : D.incoming T d i w) :
    (D.line T d w).site ((D.line T d w).enter T i).pos ∧
      ((D.line T d w).enter T i).pos≤d.L := by
  have := d.localData
  cases i with
  | inl x =>
    obtain ⟨site,_,bound⟩ := (inp.valid hw).origin_ok
    exact ⟨site,by change (D.line T d w).origin≤d.L; omega⟩
  | inr r =>
    change D.receive T d r w at licensed
    exact ⟨Reader.receive_site licensed room,by change r.pos≤d.L; have := licensed.2.1; omega⟩

theorem strict_past (her : Hereditary A) (hw : A w) (site : D.site d w J.pos)
    (enough : d.L≤J.pos) (room : J.pos+4*d.gap≤w.length)
    (licensed : D.incoming T d i w) (long : 1000*d.L≤w.length) :
    (D.line T d (w.take J.pos)).dispatch T ((D.line T d (w.take J.pos)).enter T i) J h ↔
      (D.line T d w).dispatch T ((D.line T d w).enter T i) J h := by
  have view := inp.initialLink her hw site room
  have := d.localData
  obtain ⟨start,bound⟩ := inp.initial hw long licensed
  have fromPast := (view.sites _ (Nat.zero_le _) (Nat.le_trans bound enough)).mpr start
  rw [view.sameEntry (by omega)]
  exact ⟨view.dispatch fromPast (Nat.zero_le _) (Nat.le_refl _),
    (view.flip (Nat.zero_le _)).dispatch start (Nat.zero_le _) (Nat.le_refl _)⟩

theorem install (her : Hereditary A) (hw : A w) (least : 1000*d.L≤c)
    (cap : c≤2000*d.L) (long : c+1000*d.L≤w.length)
    (licensed : D.incoming T d i w) (low : J.pos≤c) (high : c≤J.pos+d.H)
    (send : (D.line T d w).dispatch T ((D.line T d w).enter T i) J h)
    (trial : D.left (part w J.pos c) h) :
    D.sender T d i (w.take c) := by
  have := d.localData
  have len : (w.take c).length=c := by rw [List.length_take]; omega
  have s := (inp.initial hw (by omega) licensed).1
  have seen := (inp.valid hw).outgoing_site s send
  have site := Reader.head seen (by omega)
  have localSite : D.site d (w.take c) J.pos :=
    Reader.head ((Reader.lineTake low (by omega)).mpr seen) (by omega)
  refine ⟨by omega,by omega,(Reader.incoming_take least).mpr licensed,
    J,h,localSite,by omega,?_,?_⟩
  · rw [List.take_take,Nat.min_eq_left low]
    exact (inp.strict_past her hw site (by omega) (by omega) licensed (by omega)).mpr send
  rwa [len,part.take _ (Nat.le_refl _)]

theorem sender_full (her : Hereditary A) (hw : A (u++v))
    (sent : D.sender T d i u) (room : 1000*d.L≤v.length) :
    D.incoming T d i (u++v) ∧
    ∃ J h, J.pos≤u.length ∧ u.length≤J.pos+d.H ∧
      (D.line T d (u++v)).dispatch T ((D.line T d (u++v)).enter T i) J h ∧
      D.left (part (u++v) J.pos u.length) h := by
  have := d.localData
  obtain ⟨least,_,enter,J,h,site,high,ready,trial⟩ := sent
  have fromStart := (Reader.incoming_append (v:=v) least).mpr enter
  have past := site.1
  have full : D.site d (u++v) J.pos := by
    unfold Reader.site
    rw [List.take_append_of_le_length past]
    exact ⟨by rw [List.length_append]; omega,site.2⟩
  refine ⟨fromStart,J,h,past,high,?_,?_⟩
  · apply (inp.strict_past her hw full (by omega)
      (by rw [List.length_append]; omega) fromStart (by rw [List.length_append]; omega)).mp
    rwa [List.take_append_of_le_length past]
  rwa [part.take_append _ _ (Nat.le_refl _)]
end Inputs
end
end GSH.Avoider
