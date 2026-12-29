module

public import GSH.Beacon.Orders

@[expose] public section

/-! All nine entries of §19.3. A stored forecast is allowed to
have arbitrary relative positions, including its installation
or replacement coordinates. -/
set_option autoImplicit false
namespace GSH.Beacon
open Mix Mix.Residues Mix.Addresses Mix.Carry
open scoped Classical
noncomputable section
open Mixed.PacketSpec
variable {A : Type} {p : Param}

structure Past (p : Param) where
  kind : Finish p
  ref : Forecast.Address

abbrev Future (p : Param) := Forecast.Column (Color p)

def Past.row (r : Past p) : Forecast.Row (Color p) := ⟨r.kind.kind,r.ref⟩

def Past.stored (r : Row p) : Past p := ⟨r.kind,r.place.address⟩

def Past.atEnd (k : Finish p) (a : Int) : Past p := ⟨k,Forecast.pos a⟩

def Future.place (k : Forecast.Start (Color p)) (x : Int) : Future p := ⟨k,Forecast.pos x⟩

def Signed (T : Tables p) (r : Past p) (c : Future p) := T.channel.table.signed r.row c

theorem Past.storedRow (T : Tables p) (r : Row p) (c : Future p) :
    Signed T (stored r) c ↔ T.channel.table.signed r.reveal c := Iff.rfl

theorem free {q : A → Prop} (f : A → Mask p) (h : Mix.Small q p.B) :
    ∃ x, ∀ a, q a → ¬(f a).val x := by
  have sm := h.bind (n:=p.B) (r:=fun a => (f a).val) (fun a _ => (f a).property)
  obtain ⟨x,ok⟩ := finFree sm (by
    have := space p.B
    unfold palette at this
    omega)
  exact ⟨x,fun a e hit => ok ⟨a,e,hit⟩⟩

namespace Tables
variable (T : Tables p) {L : Past p → Prop} {R : Future p → Prop}

def forbidden (a : Int) (r : Past p) : Mask p :=
  match r.kind with
  | .high Z _ => Z
  | .lowV Z _ => Z
  | .singleU => T.channel.E ((a-r.ref.single)%p.single)

theorem avoid (a : Int) (l : Mix.Small L p.B) :
    ∃ x, ∀ r, L r →
      ¬Signed T r (Future.place (.high x) a) ∧ ¬Signed T r (Future.place (.lowU x) a) := by
  obtain ⟨x,h⟩ := free (T.forbidden a) l
  refine ⟨x,?_⟩
  rintro ⟨k,b⟩ hr
  have e := h _ hr
  cases k <;> exact ⟨e,e⟩

def reverse (a : Int) (c : Future p) : Mask p :=
  T.channel.R ((c.atStart.opposite-a)%p.opposite)

def named (c : Future p) : Color p :=
  match c.kind with
  | .high x | .lowU x => x
  | .singleV => ⟨0,by omega⟩

theorem cover (a : Int) (r : Mix.Small R p.B) :
    ∃ Z z, ∀ c, R c →
      Signed T (Past.atEnd (.high Z z) a) c ∧ Signed T (Past.atEnd (.lowV Z z) a) c := by
  obtain ⟨z,h⟩ := free (T.reverse a) r
  let Z : Mask p := ⟨_,r.image named⟩
  refine ⟨Z,z,?_⟩
  rintro ⟨k,b⟩ hr
  have e := h _ hr
  have yes : Z.val (named ⟨k,b⟩) := ⟨_,hr,rfl⟩
  cases k
  · exact ⟨yes,yes⟩
  · exact ⟨yes,yes⟩
  · exact ⟨e,e⟩

def insist (r : Past p) : Need (Color p) :=
  ⟨-r.ref.opposite,true,match r.kind with
    | .high _ z | .lowV _ z => z
    | .singleU => ⟨0,by omega⟩⟩

def accept (c : Future p) : Need (Color p) := ⟨c.atStart.single,false,named c⟩

theorem singleV {r : Past p} {d : Int}
    (bit : T.S.test ((d-r.ref.binary)%T.S.order)=false)
    (need : T.R.E ((insist r).atCut d%T.R.order) (insist r).val) :
    ¬ Signed T r (Future.place .singleV d) := by
  obtain ⟨k,a⟩ := r
  simp only [insist,Need.atCut,ite_true,show -a.opposite+d=d-a.opposite by omega,T.right] at need
  rw [T.bin] at bit
  cases k
  · exact fun no => no need
  · exact Bool.eq_false_iff.mp bit
  · exact fun no => no need

theorem singleU {c : Future p} {d : Int}
    (bit : T.S.test ((c.atStart.binary-d)%T.S.order)=true)
    (need : T.E.E ((accept c).atCut d%T.E.order) (accept c).val) :
    Signed T (Past.atEnd .singleU d) c := by
  obtain ⟨k,a⟩ := c
  rw [T.left] at need
  rw [T.bin] at bit
  cases k
  · exact need
  · exact need
  · exact bit

end Tables

end
end GSH.Beacon
