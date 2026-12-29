"""In-memory negative tests with no reliance on the archive manifest."""
import json
import runpy
from pathlib import Path
from copy import deepcopy

base = Path(__file__).resolve().parent
verify = runpy.run_path(str(base/"verify.py"))["verify"]
cert = json.loads((base/"certificate.json").read_text(encoding="utf-8"))
verify(cert)
bad_sets = deepcopy(cert["edge_case_tests"])
bad_sets[1][-1] -= 1
cases = dict(orientation="reverse the entire even legs", lambda_power=2,
             degree_moment_upper="1/2",squared_norm_upper="1/3",
             resolvent_lower="3/4",mass_upper="11/5",downward_variation="3",
             envelope="39/5",variance="7/3",standard_deviation_upper_factor="8/5",
             linear_term=1,even_offset=159,odd_offset=213,distinct_even_start=18,
             distinct_odd_start=21,edge_case_tests=bad_sets)
for k,v in cases.items():
    alt=deepcopy(cert)
    alt[k]=v
    try:
        verify(alt)
    except ValueError:
        continue
    raise RuntimeError("incorrectly accepted mutation in "+k)
print("PASS balanced negative tests",len(cases))
