module

public import GSH.Mixed.PostData

@[expose] public section

/-!
A cache entry comes from the unique right incidence attached
to this site. A prior dismissal, a mate or the absence of
permission for its own application cannot blank the entry.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider GSH.Recall
open scoped Classical
noncomputable section
variable {α β M D V : Type} {d L : Nat} {g : RawScale} {s : GSH.Sites.Scale}

open GSH.Incidence GSH.Mixed.PacketSpec
variable {p : Param} {U : GSH.Beacon.Tables p} {n b : Nat}
  {D₀ : GSH.Beacon.Ports U n} {Aux : Type}
  {T : Action α M V} {R : Raw α g} {C : Code α M}
  {F : Almanac T R s C L (Record D₀ M V b Aux)}
  {w v : Journal α M (Record D₀ M V b Aux) g.d}
  {a c z : PortRef α M V D₀ b Aux g.d}
  {i j k q r m : Nat}

open Journal Hot
variable {t t' x y : Incidence.Program α M V D₀ b Aux g.d}

namespace Almanac
variable (F)

def atPost (t : Incidence.Program α M V D₀ b Aux g.d) (i j : Nat) :=
  WellFormed L t ∧ j<(F.line t).bound ∧ (F.line t).pick i=j ∧
    ∃ a : PortRef α M V D₀ b Aux g.d, PortRef.normalized L t i=some a ∧ a.Writes

theorem at_arc : Arc F.atPost := by
  have o := PortRef.finite (d:=g.d) F.ha F.hm F.hd F.length_pos
  apply ((F.cold.toTiming.after 0).two o.left
    (fun q d => q ∧ ∃a : PortRef α M V D₀ b Aux g.d, d=some a ∧ a.Writes)).iff
  intro t i j _ _
  simp only [atPost,Nat.add_zero,and_assoc]

def fetch (t : Incidence.Program α M V D₀ b Aux g.d) (i : Nat) :=
  (PortRef.normalized L t i).map PortRef.cache

def readPost (t : Incidence.Program α M V D₀ b Aux g.d) (j : Nat) :=
  (Earlier.value (fun t i j (_ : Unit) => F.atPost t i j)
    (fun t i _ _ => fetch (L:=L) t i) t j).join

variable {F}

theorem at_origin (h : F.atPost t i j) :
    ∃ a : PortRef α M V D₀ b Aux g.d, a.Known L t ∧ a.output=i ∧ a.Writes ∧
       a.output<j ∧ (F.line t).pick a.output=j ∧ (F.line t).post j := by
  obtain ⟨u,b,rfl,w,s,x⟩ := h
  obtain ⟨a,g,rfl,rfl⟩ := PortRef.reads_norm s
  have p := g.post u b
  exact ⟨a,g,rfl,x,p.1,rfl,p.2.2 x⟩

theorem at_actual (g : WellFormed L t) (h : a.Known L t) (k : a.Writes)
    (live : (F.line t).pick a.output<(F.line t).bound) :
    F.atPost t a.output ((F.line t).pick a.output) :=
  ⟨g,live,rfl,a.norm,h.norm F.length_pos,k⟩

variable (F)

theorem only_post : Earlier.Unique (fun t i j (_ : Unit) => F.atPost t i j) := by
  intro t i k j x y _ _ h l
  obtain ⟨a,u,rfl,_,_,rfl,_⟩ := at_origin h
  obtain ⟨c,z,rfl,_,_,e,_⟩ := at_origin l
  have w := u.same_post z h.1 h.2.1 e.symm
  exact ⟨congrArg PortRef.output w,rfl⟩

theorem post_marked : Marked F.readPost := by
  have k := PortRef.finite (d:=g.d) F.ha F.hm F.hd F.length_pos
  have p : Arc (fun t i (_ : Nat) (_ : Unit) => fetch (L:=L)
      (t : Incidence.Program α M V D₀ b Aux g.d) i) :=
    k.left.map (fun x _ => x.map PortRef.cache)
  exact (Earlier.marked (F.at_arc.map (fun a (_ : Unit) => a)) p F.only_post).map Option.join

variable {F} {o : Cached p M V}

theorem post_exact (g : WellFormed L t) (h : a.Known L t) (k : a.Writes)
    (live : (F.line t).pick a.output<(F.line t).bound) :
    F.readPost t ((F.line t).pick a.output)=some a.cache := by
  have r := Nat.le_of_lt (h.post g live).1
  have eq := Earlier.known (t:=t) (p:=fun t i j (_ : Unit) => F.atPost t i j) F.only_post (fun t i _ _ => fetch (L:=L) t i) r
    (a:=()) (at_actual g h k live)
  rw [readPost,eq]
  change fetch (L:=L) t a.output=_
  simp only [fetch,h.norm F.length_pos,Option.map_some,PortRef.cache_norm]

theorem post_valid (h : F.readPost t j=some o) :
    WellFormed L t ∧ j<(F.line t).bound ∧ (F.line t).post j ∧
      ∃ a : PortRef α M V D₀ b Aux g.d,
        a.Known L t ∧ a.Writes ∧ a.output<j ∧ (F.line t).pick a.output=j ∧ a.cache=o := by
  rw [readPost] at h
  obtain ⟨i,_,_,g,k⟩ := Earlier.used
    (show Earlier.value (fun t i j (_ : Unit) => F.atPost t i j)
      (fun t i _ _ => fetch (L:=L) t i) t j=some (some o) from by
        cases e : Earlier.value (fun t i j (_ : Unit) => F.atPost t i j) (fun t i _ _ => fetch (L:=L) t i) t j <;> rw [e] at h <;> first | contradiction | exact congrArg some h)
  obtain ⟨a,u,rfl,y,l,e,p⟩ := at_origin g
  refine ⟨g.1,g.2.1,p,a,u,y,l,e,?_⟩
  simpa only [fetch,u.norm F.length_pos,Option.map_some,PortRef.cache_norm,Option.some.injEq] using k

end Almanac
end
end GSH.Mixed.Cold
