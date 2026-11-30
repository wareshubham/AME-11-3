"""Record Linux child-process high-water RSS and wall time."""
import resource
import subprocess
import sys
import time
from pathlib import Path

start = time.monotonic()
status = subprocess.run(sys.argv[2:]).returncode
rss = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
Path(sys.argv[1]).write_text(f"peak_rss_kib={rss}\nwall_seconds={time.monotonic()-start:.3f}\n")
sys.exit(status if status >= 0 else 128-status)
