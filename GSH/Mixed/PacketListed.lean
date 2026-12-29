module

public import GSH.Mixed.PacketSpec
public import GSH.Stages.Finite

@[expose] public section

/-!
Finite packet alphabets, independent of the coarse clock, the
later alignment and the census of literal port controls.
-/
set_option autoImplicit false
namespace GSH.Mixed.PacketSpec
open GSH.Stages (listed_inj listed_pi)
open scoped Classical
noncomputable section

variable (p : Param) {M V : Type}

theorem sum_listed {A B : Type} (a : Listed A) (b : Listed B) : Listed (A ⊕ B) := by
  obtain ⟨l,hl⟩ := a
  obtain ⟨r,hr⟩ := b
  refine ⟨l.map Sum.inl++r.map Sum.inr,?_⟩
  intro x
  cases x with
  | inl x => exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨x,hl x,rfl⟩))
  | inr x => exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨x,hr x,rfl⟩))

theorem bools : Listed Bool := ⟨[true,false],by intro b; cases b <;> simp⟩

theorem props : Listed Prop := by
  refine ⟨[True,False],?_⟩
  intro v
  by_cases h : v <;> simp [h]

theorem color : Listed (Color p) := Listed.fin _

theorem mask : Listed (Mask p) :=
  listed_inj (listed_pi (color p) (fun _ => props)) Subtype.val (fun _ _ h => Subtype.ext h)

theorem position : Listed (Position p) := by
  apply listed_inj ((Listed.fin _).prod ((Listed.fin _).prod (Listed.fin _)))
    (fun x => (x.single,x.opposite,x.binary))
  rintro ⟨_,_,_⟩ ⟨_,_,_⟩
  simp

theorem finish : Listed (Finish p) := by
  let pack : Finish p → Option (Bool × Mask p × Color p)
    | .high z x => some (false,z,x)
    | .lowV z x => some (true,z,x)
    | .singleU => none
  apply listed_inj (bools.prod ((mask p).prod (color p))).opt pack
  intro a b
  cases a <;> cases b <;> simp [pack]

theorem row : Listed (Row p) := by
  apply listed_inj ((finish p).prod (position p))
    (fun x => (x.kind,x.place))
  rintro ⟨_,_⟩ ⟨_,_⟩
  simp

theorem field : Listed (Field p) := by
  apply listed_inj ((row p).prod (bools))
    (fun x => (x.row,x.always))
  rintro ⟨_,_⟩ ⟨_,_⟩
  simp

theorem cell : Listed (Cell p) := (Listed.fin _).prod (Listed.fin _)
theorem rows : Listed (Rows p) := listed_pi (cell p) (fun _ => (field p).opt)
theorem recent : Listed (Recent p) := listed_pi (Listed.fin _) (fun _ => (Listed.fin _).opt)

theorem replacement : Listed (Replacement p) := by
  apply listed_inj ((rows p).prod (((row p).opt).prod (((cell p).opt).prod (recent p))))
    (fun x => (x.rows,x.dedicated,x.designated,x.recent))
  rintro ⟨_,_,_,_⟩ ⟨_,_,_,_⟩
  simp

theorem hName : Listed (HName p) := by
  apply listed_inj ((Listed.fin _).prod ((Listed.fin _).opt))
    (fun x => (x.count,x.rank))
  rintro ⟨_,_⟩ ⟨_,_⟩
  simp

theorem vName : Listed (VName p) := by
  apply listed_inj ((Listed.fin _).prod ((Listed.fin _).opt))
    (fun x => (x.count,x.rank))
  rintro ⟨_,_⟩ ⟨_,_⟩
  simp


variable (hm : Listed M) (hv : Listed V)
include hm hv

theorem recall_listed : Listed (Recall p M V) := by
  apply listed_inj ((Listed.fin _).prod ((bools).prod (listed_pi hm (fun _ => hv))))
    (fun x => (x.age,x.install,x.b))
  rintro ⟨_,_,_⟩ ⟨_,_,_⟩
  simp

theorem hAction : Listed (HAction p M V) := by
  apply listed_inj ((replacement p).prod (recall_listed p hm hv))
    (fun x => (x.history,x.post))
  rintro ⟨_,_⟩ ⟨_,_⟩
  simp

theorem response : Listed (Response p M V) := by
  apply listed_inj ((mask p).prod ((color p).prod ((hv).prod ((listed_pi (Listed.fin _) (fun _ => hName p)).prod (hAction p hm hv)))))
    (fun x => (x.Z,x.z,x.y,x.options,x.action))
  rintro ⟨_,_,_,_,_⟩ ⟨_,_,_,_,_⟩
  simp

theorem proposal : Listed (Proposal p M V) := by
  apply listed_inj ((color p).prod ((hv).prod (response p hm hv)))
    (fun x => (x.x,x.claim,x.data))
  rintro ⟨_,_,_⟩ ⟨_,_,_⟩
  simp

theorem explicit : Listed (Explicit p M V) := by
  apply listed_inj ((row p).prod ((hName p).prod ((hAction p hm hv).prod (listed_pi hm (fun _ => hv)))))
    (fun x => (x.row,x.target,x.action,x.b))
  rintro ⟨_,_,_,_⟩ ⟨_,_,_,_⟩
  simp

theorem install : Listed (Install p M V) :=
  sum_listed (recall_listed p hm hv) (explicit p hm hv)

theorem lowPlan : Listed (LowPlan p M V) := by
  apply listed_inj (((vName p).opt).prod ((replacement p).prod ((install p hm hv).opt)))
    (fun x => (x.target,x.history,x.request))
  rintro ⟨_,_,_⟩ ⟨_,_,_⟩
  simp

theorem rightPacket : Listed (RightPacket p M V) := by
  apply listed_inj ((mask p).prod ((color p).prod ((hv).prod (lowPlan p hm hv))))
    (fun x => (x.Z,x.v,x.y,x.plan))
  rintro ⟨_,_,_,_⟩ ⟨_,_,_,_⟩
  simp

theorem payload : Listed (Payload p M V) :=
  sum_listed (rightPacket p hm hv) (explicit p hm hv)
end
end GSH.Mixed.PacketSpec
