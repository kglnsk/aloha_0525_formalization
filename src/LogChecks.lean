import Logs0
import Logs1
import Logs2
import Logs3
import Logs4
namespace Aloha.Numeric
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

theorem logChecks : rows.all Row.check = true := by
  simp only [rows,List.all_cons,List.all_nil,Bool.true_and,
    log000,log001,log002,log003,log004,log005,log006,log007,log008,log009,
    log010,log011,log012,log013,log014,log015,log016,log017,log018,log019,
    log020,log021,log022,log023,log024,log025,log026,log027,log028,log029,
    log030,log031,log032,log033,log034,log035,log036,log037,log038,log039,
    log040,log041,log042,log043,log044,log045,log046,log047,log048,log049,
    log050,log051,log052,log053,log054,log055,log056,log057,log058,log059,
    log060,log061,log062,log063,log064,log065,log066,log067,log068,log069,
    log070,log071,log072,log073,log074,log075,log076,log077,log078,log079,
    log080,log081,log082,log083,log084,log085,log086,log087,log088,log089,
    log090,log091,log092,log093,log094,log095,log096,log097,log098,log099,
    log100,log101,log102,log103,log104,log105,log106,log107,log108,log109]

theorem logChecked {r : Row} (h : r ∈ rows) : normalTest r.n r.z = true :=
  List.all_eq_true.mp logChecks r h

#print axioms logChecked
end Aloha.Numeric
