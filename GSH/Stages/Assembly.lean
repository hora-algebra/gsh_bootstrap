module

public import GSH.Stages.Candidate

@[expose] public section

/-!
The complete tuple construction of §2.6. The split at a desired total is
made once per bin *before* the passive restrictions. No simultaneous
choice at an unknown future alphabet is required.
-/

set_option autoImplicit false
namespace GSH.Stages
open Pack
variable {s k c : Nat} {δ : Int} {E : Fin s → Type} {D : Demand s}

namespace Tower
variable (a : Tower E D δ k c)

/-- At most 69 of the already chosen candidates per reader are lost.
The dummy self-coordinate need not be charged, but charging it is harmless. -/
theorem available (t : Bin s → a.T) (bin : ∀ j, a.bin (t j)=j) (z : a.X) :
    ∃ r, a.Allowed (t r) z := by
  let bad (i : Fin s) (r : Bin s) :=
    (a.stage i).veto (a.ident i (t r)) (a.point i z) (block z i)
  have cost (i : Fin s) : Mix.Small (bad i) 69 := by
    apply ((a.stage i).exclusions (a.point i z) (block z i)).inverse (fun r => a.ident i (t r))
    · exact fun _ h => h
    · exact fun r v _ _ h => (bin r).symm.trans ((ident_bin h).trans (bin v))
  have bound := Mix.Small.overList (r:=bad) (List.finRange s) (fun i _ => cost i)
  have long : (List.finRange s).length * 69 < (List.finRange (bins s)).length := by
    rw [List.length_finRange (n:=s), List.length_finRange (n:=bins s)]
    unfold bins
    omega
  obtain ⟨r,_,no⟩ := bound.avoid (Count.fin_nd (bins s)) long
  exact ⟨r,fun i _ g => no ⟨i,Count.fin_mem i,g⟩⟩

theorem cover (z : a.X) (ok : ∀ j, Digit ((base a.p).B j) (z j))
    (i : Fin s) (e : E i) (u : D i (past a.p i)) (v : Fin c)
    (js : List (Pos a.p)) (short : js.length≤k) :
    ∃ t x y, ((a.stage i).lab t).1=e ∧ (a.stage i).aux t=u ∧ (a.stage i).copy t=v ∧
      a.L ⟨i,t⟩ x ∧ a.R ⟨i,t⟩ y ∧ valSum x y=z ∧
      ∀ j ∈ js, ∀ x', a.L ⟨i,t⟩ x' → x' j=x j := by
  obtain ⟨t,chosen⟩ := Classical.axiomOfChoice (candidates (a:=a) ok i e u v js short)
  have bin (r : Bin s) : a.bin ⟨i,t r⟩=r := (chosen r).2.2.2.1
  obtain ⟨r,permit⟩ := a.available (fun r => ⟨i,t r⟩) bin z
  obtain ⟨lab,data,copy,_,ext,cl,om,x,y,g,right,common,pass,eq,fix⟩ := chosen r
  refine ⟨t r,x,y,lab,data,copy,g,⟨right,common,pass,x,g,?_⟩,eq,fix⟩
  rw [eq]
  exact ⟨ext,permit,cl,om⟩

noncomputable def report : Report E D δ k c where
  part := a.p
  label := fun i => (a.stage i).lab
  aux := fun i => (a.stage i).aux
  copy := fun i => (a.stage i).copy
  claim := a.claim
  read := a.read
  L := a.L
  R := a.R
  lb := lb
  rb := rb
  foreign := fun h => h.2.2
  agree := agree
  cross := fun n g r e => cross n g r e
  cover := a.cover

end Tower

/-- The staged signed reporting lemma on digit tuples (§2.6), with a
dependent demand for each new stage. -/
theorem staged (he : ∀ i, Listed (E i)) (hd : ∀ i h, Listed (D i h))
    (p : 0<δ) (k c : Nat) : Nonempty (Report E D δ k c) := by
  obtain ⟨a⟩ := tower he hd p k c
  exact ⟨a.report⟩

theorem goal (δ : Int) (k c : Nat) : Goal (E:=E) (D:=D) δ k c :=
  fun he hd p => staged he hd p k c

end GSH.Stages
