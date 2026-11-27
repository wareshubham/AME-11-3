import json
import sys
import numpy as np
from numerical import evaluate

if __name__=="__main__":
    print(json.dumps(evaluate(np.load(sys.argv[1],allow_pickle=False))))
