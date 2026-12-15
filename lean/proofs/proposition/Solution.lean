-- trureturing-ref: 9f3df207efc51ac37b4149a730a230a0d67cb5d9
import Target
import D5.S3.Combinatorics.Graph.VertexConnectivity.ShapeL

open D5.S3.Combinatorics.Graph.VertexConnectivity

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  unfold wishpool_target_prop
  rintro ⟨n, d, G, U, adj, h⟩
  letI := adj
  obtain ⟨hd, hcomp, hconn, hreg, hshape, heq⟩ := h
  unfold BasicPotocnikShapeL at hshape
  obtain ⟨hpres, hvertex, houtside, hinternal, hcross, hintTrans, hcrossTrans⟩ := hshape
  have hL : ShapeL G U := {
    preserves := hpres
    vertex_trans := hvertex
    no_adj_outside := houtside
    internal_nonempty := hinternal
    cross_nonempty := hcross
    internal_trans := hintTrans
    cross_trans := hcrossTrans
  }
  have hbound : Nat.minFac d + 1 ≤ BasicPotocnikVertexConnectivity G :=
    minFac_add_one_le_vertexConnectivity hd hcomp hconn hreg hL
  rw [heq] at hbound
  omega
