module

public import GSH.Mixed.Challenge

@[expose] public section

/-!
Disclosure of the chronological table. Two continuations may
differ on every field of an unsettled high visit and on all
yet unknown consequences of a low start. The mathematical
candidate set is related by index, not by a promise to have
the same eventual winners on both continuations.
-/
set_option autoImplicit false
namespace GSH.Mixed.Hot.Booklet
open GSH.Pay GSH.Control GSH.Beacon PacketSpec
open scoped Classical
noncomputable section
variable {p : Param} {K U V : Type} {i j x : Nat}

variable (B F : Booklet p K U V) (A : FrameTimes) (T : Beacon.Tables p)

/-- The fields used by a settled earlier forecast. The launch,
end and row are not required to be disclosed simultaneously. -/
def Agrees (i : Nat) :=
  (B.notice i).last=(F.notice i).last ∧
  B.clock (B.notice i).last=F.clock (F.notice i).last ∧
  B.line i=F.line i ∧ ((B.notice i).isSlot → ((B.notice i).weak ↔ (F.notice i).weak))

structure Notice (x : Nat) : Prop where
  equality : B.clock (x+1)=F.clock (x+1)
  starts : ∀ i, i≤x → B.clock i=F.clock i ∧ ((B.notice i).isSlot ↔ (F.notice i).isSlot)
  last : ∀ i, i≤x → i=0 ∨ B.clock i+A.delay≤B.clock (x+1) → B.Agrees F i
  first : ∀ i, i≤x → (B.notice i).isSlot ∨ B.clock i<B.clock (x+1) → B.ear i=F.ear i

namespace Notice
variable {B F A} (e : B.Notice F A x)
include e

def rows : Episode.Readings (B.episode A T) (F.episode A T)
    (Nat × Prop × Beacon.Past p) (Nat × Prop × Beacon.Future p)
    (applyAt x) A.delay where
  positive := A.lag
  near := rfl
  time := by rw [B.application_block,F.application_block,e.equality]

  opened := by
    intro i h
    have old : i≤x := before_apply.mp (h.elim id id)
    obtain ⟨n,m⟩ := e.starts i old
    rw [B.start,F.start]
    refine ⟨rfl,n,?_⟩
    change B.kind i=F.kind i
    simp [kind,m]
  left := B.line
  right := F.line
  earlier := B.ear
  later := F.ear
  test := predicts T
  avoid := fun a b => ¬ predicts T a b
  predictLeft _ _ := Iff.rfl
  predictRight _ _ := Iff.rfl
  checkLeft _ _ := Iff.rfl
  checkRight _ _ := Iff.rfl
  reading := by
    intro i h loaded
    unfold Episode.loaded at loaded
    rw [B.start,B.application_block] at loaded
    have k := e.last i (before_apply.mp h) (loaded.imp_left B.old.mp)
    rw [B.finish,F.finish]
    exact ⟨congrArg issue k.1,k.2.1,k.2.2.1,fun g => k.2.2.2 (B.slot.mp g)⟩
  visible := by
    intro i h known
    unfold Episode.visible at known
    rw [B.start,B.application_block] at known
    exact e.first i (before_apply.mp h) (known.imp_left B.slot.mp)

theorem shared : (B.episode A T).Disclosed (F.episode A T) (applyAt x) A.delay :=
  (e.rows T).disclosures
end Notice

def atPoint (i x : Nat) := B.valid A T i ∧ (B.request i).pos=x

theorem listed (h : B.atPoint A T i x) : i≤x :=
  h.2 ▸ (B.range A T h.1.2.2).1

theorem active :
    (B.board A T).active i (applyAt x) ↔ B.atPoint A T i x := by
  constructor
  · rintro ⟨_,a,k⟩
    change applyAt _=applyAt _ at k
    exact ⟨a,by unfold applyAt at k;omega⟩

  · rintro ⟨a,h⟩
    have r := B.range A T a.2.2
    exact ⟨(B.in_names i).mpr (by omega),a,congrArg applyAt h⟩

def Mature (i x : Nat) :=
  (B.request i).terminal=false ∧ (i=0 ∨ B.clock i+A.near+A.delay≤B.clock (x+1)) ∧
  ((B.request i).general=false → ∀ j, j≤x → B.kind j=.visit → B.clock j<B.clock (x+1))

theorem opening (h : B.atPoint A T i x) (k : B.Mature A i x) :
    (B.episode A T).Opening i (applyAt x) A.delay := by
  refine ⟨h.1.2.2,congrArg applyAt h.2,k.1,?_,?_⟩
  · unfold Episode.matureBy
    rw [B.start,B.application_block]
    exact k.2.1.imp_left B.old.mpr
  intro gen j visit lo
  rw [B.start,B.application_block]
  exact k.2.2 gen j (before_apply.mp lo) visit

variable {α M D : Type} {d : Nat}

def Placed (s : Geom.Tape α M D d) :=
  ∀ i, B.valid A T i → (B.page A T).legal s i

theorem projected {s : Geom.Tape α M D d} (e : B.Placed A T s) :
    ((B.page A T).board s).active i (applyAt x) ↔ B.atPoint A T i x := by
  rw [←B.active]
  exact ⟨fun ⟨l,⟨k,_⟩,w⟩ => ⟨l,k,w⟩,
    fun ⟨l,k,w⟩ => ⟨l,⟨k,e i k⟩,w⟩⟩

structure Shared (L : Limits) (C D : GSH.Pay.Tape K) (x : Nat) : Prop where
  known : B.Notice F A x
  rank : ∀ i, B.atPoint A T i x ↔ F.atPoint A T i x
  age : ∀ i, B.atPoint A T i x → B.Mature A i x ∧ F.Mature A i x
  general : ∀ i, B.atPoint A T i x → (B.request i).general=(F.request i).general
  access : ∀ i, B.atPoint A T i x → Offer.Same L C D
    (B.request i).order (F.request i).order
  cost : ∀ i, B.atPoint A T i x → (B.request i).correction=(F.request i).correction

namespace Shared
variable {L : Limits} {B F A T}
variable {c a : GSH.Pay.Tape K}
variable {s t : Geom.Tape α M D d}
variable (r : B.Shared F A T L c a x) (b : B.Placed A T s) (f : F.Placed A T t)
include r b f

theorem identical :
    SharedSite L ((B.page A T).board s) ((F.page A T).board t) c a (applyAt x) A.delay := by
  refine ⟨r.known.shared T,?_,?_,?_,?_⟩

  · intro i
    exact (B.projected A T b).trans ((r.rank i).trans (F.projected A T f).symm)
  · intro i z
    have y := (B.projected A T b).mp z
    obtain ⟨v,w⟩ := r.age i y
    exact ⟨B.opening A T y v,F.opening A T ((r.rank i).mp y) w⟩
  · exact fun i y => r.general i ((B.projected A T b).mp y)
  · exact fun i y => r.access i ((B.projected A T b).mp y)

end Shared
end
end GSH.Mixed.Hot.Booklet

