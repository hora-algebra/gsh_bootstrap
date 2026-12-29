module

public import GSH.Mixed.PacketSpec

@[expose] public section

/-!
Row data in the early packet and the signed table. Moving an
occurrence or a supplied forecast through a later origin preserves
its signed comparisons exactly in all three channels.
-/
set_option autoImplicit false
namespace GSH.Mixed.PacketSpec
open GSH.Pay
open scoped Classical
noncomputable section
variable {p : Param} {M V : Type}

structure Channels (p : Param) where
  E : Int → Mask p
  R : Int → Mask p
  bit : Int → Bool

def Channels.table (u : Channels p) : Forecast.Table (Color p) where
  first := p.single
  third := p.opposite
  both := p.binary
  E := fun n => (u.E n).val
  R := fun n => (u.R n).val
  bin := u.bit

def Finish.kind : Finish p → Forecast.Finish (Color p)
  | .high z x => .high z.val x
  | .singleU => .singleU
  | .lowV z x => .lowV z.val x

def packetPositionResidue {n : Nat} (yes : 0<n) (j : Int) : Fin n :=
  ⟨(j%n).toNat,by
    have := Int.emod_lt_of_pos j (show 0<(n : Int) by omega)
    omega⟩

private theorem read {n : Nat} (yes : 0<n) (j : Int) :
    ((packetPositionResidue yes j).val : Int)=j%n := by
  unfold packetPositionResidue
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ (show (n : Int)≠0 by omega))

def Position.store (p : Param) (x : Forecast.Address) : Position p :=
  ⟨packetPositionResidue p.positive.1 x.single,packetPositionResidue p.positive.2.1 x.opposite,
    packetPositionResidue p.positive.2.2 x.binary⟩

def Position.ofInt (p : Param) (x : Int) : Position p := .store p (Forecast.pos x)

def Position.address (x : Position p) : Forecast.Address :=
  ⟨x.single,x.opposite,x.binary⟩

def Position.shift (x : Position p) (t : Int) : Position p :=
  .store p ⟨x.single.val-t,x.opposite.val-t,x.binary.val-t⟩

theorem Position.shifted (u : Channels p) (x : Position p) (t : Int) :
    (x.shift t).address=u.table.shift t x.address := by
  simp only [address,shift,store,read,Forecast.Table.shift,Channels.table]

theorem Position.relative (u : Channels p) (x t : Int) :
    (ofInt p (x-t)).address=u.table.shift t (Forecast.pos x) := by
  simp only [address,ofInt,store,read,Forecast.Table.shift,Channels.table,Forecast.pos]

theorem Position.ext {x y : Position p} (h : x.address=y.address) : x=y := by
  cases x
  cases y
  simp [address] at h
  simp only [Position.mk.injEq]; exact ⟨Fin.ext (by omega),Fin.ext (by omega),Fin.ext (by omega)⟩

theorem Position.twice (u : Channels p) (x : Position p) (s t : Int) :
    (x.shift s).shift t=x.shift (s+t) := by
  apply Position.ext
  rw [shifted u,shifted u,shifted u,Forecast.Table.shift_twice]

def Row.reveal (r : Row p) : Forecast.Row (Color p) :=
  ⟨r.kind.kind,r.place.address⟩

def Row.shift (r : Row p) (t : Int) : Row p := ⟨r.kind,r.place.shift t⟩

theorem Row.shifted (u : Channels p) (r : Row p) (t : Int) :
    (r.shift t).reveal=u.table.store t r.reveal := by
  simp only [reveal,shift,Position.shifted u,Forecast.Table.store]

def Row.issue (kind : Finish p) (x : Int) : Row p := ⟨kind,.ofInt p x⟩

def Row.exact (kind : Finish p) (x : Int) : Forecast.Row (Color p) :=
  ⟨kind.kind,Forecast.pos x⟩

theorem Row.relative (u : Channels p) (kind : Finish p) (x t : Int) :
    (issue kind (x-t)).reveal=u.table.store t (exact kind x) := by
  simp only [issue,reveal,exact,Forecast.Table.store,Position.relative u]

theorem Row.shift_issue (u : Channels p) (kind : Finish p) (x t : Int) :
    (issue kind x).shift t=issue kind (x-t) := by
  have start := Position.relative u x 0
  rw [Int.sub_zero] at start
  unfold issue shift
  congr 1 <;>
    (apply Position.ext
     rw [Position.shifted u,start,Forecast.Table.shift_twice,Int.zero_add,Position.relative u])

theorem Row.signed (u : Channels p) (kind : Finish p) (x t : Int)
    (c : Forecast.Column (Color p)) :
    u.table.signed (issue kind (x-t)).reveal (u.table.offer t c) ↔
    u.table.signed (exact kind x) c := by
  rw [relative u,Forecast.Table.moved]

def Row.isH (r : Row p) :=
  match r.kind with
  | .lowV .. => false
  | _ => true

theorem Row.revealed {u v : Row p} (h : u.reveal=v.reveal) : u=v := by
  obtain ⟨x,p⟩ := u
  obtain ⟨y,q⟩ := v
  obtain ⟨eq,pos⟩ := Forecast.Row.mk.inj h
  have same : p=q := Position.ext pos
  subst q
  have : x=y := by
    cases x <;> cases y <;> simp [Finish.kind] at eq ⊢
    · exact ⟨Subtype.ext eq.1,eq.2⟩
    · exact ⟨Subtype.ext eq.1,eq.2⟩
  rw [this]

def Response.forecast (r : Response p M V) := Finish.high r.Z r.z
def RightPacket.forecast (r : RightPacket p M V) := Finish.lowV r.Z r.v

end
end GSH.Mixed.PacketSpec
