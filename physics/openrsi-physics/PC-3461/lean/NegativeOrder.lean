import NegativeGeometry
import OrderAll
import SturmHomogeneous

/- Combined global classification and homogeneous threshold. -/
noncomputable section
open Set Topology
namespace PC3461.Catalog
variable {X Y : Point}

theorem homogeneous_order (h : X ∈ otherSet) (q w : Label)
    (m : Y ∈ closure (connectedComponentIn otherSet X) ∨
      localClass Y ∈ closure (connectedComponentIn (localPart otherSet) (localClass X)) ∨
      totalClass (Y,w) ∈ closure
        (connectedComponentIn (totalPart otherSet) (totalClass (X,q))))
    {a : ℝ} (u : EqOn (Nodal.warp (shooting Y)) (fun _ => a) (Nodal.segment (shooting Y))) :
    a = Sturm.mass X.order :=
  (Sturm.spectrum u).mp (attachment_order h q w m).1

#print axioms homogeneous_order
end PC3461.Catalog
end
